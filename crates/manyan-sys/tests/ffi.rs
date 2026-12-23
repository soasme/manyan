use std::ffi::{CStr, CString, c_int};
use std::sync::Mutex;

use manyan_sys as sys;

static LOCK: Mutex<()> = Mutex::new(());

fn write_spec(dir: &std::path::Path, name: &str, body: &str, cfg: Option<&str>) -> CString {
    std::fs::write(dir.join(format!("{name}.tla")), format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
    if let Some(cfg) = cfg {
        std::fs::write(dir.join(format!("{name}.cfg")), cfg).unwrap();
    }
    CString::new(dir.join(name).to_string_lossy().as_ref()).unwrap()
}

unsafe fn base_options(spec: &CStr) -> sys::ManyanOptions {
    let mut opts: sys::ManyanOptions = unsafe { std::mem::zeroed() };
    opts.spec = spec.as_ptr();
    opts.check_deadlock = 1;
    opts.workers = 1;
    opts
}

#[test]
fn std_init_is_idempotent() {
    let _g = LOCK.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(unsafe { sys::manyan_std_init() }, 0);
    assert_eq!(unsafe { sys::manyan_std_init() }, 0);
}

#[test]
fn options_layout_and_modes() {
    let _g = LOCK.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(unsafe { sys::manyan_std_init() }, 0);
    let dir = tempfile::tempdir().unwrap();

    // Simulation mode (checks simulate, seed, seed_given, result fields)
    let sim_spec = write_spec(
        dir.path(),
        "Sim",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 2",
        Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"),
    );
    let mut result: sys::ManyanResult = unsafe { std::mem::zeroed() };
    let mut opts = unsafe { base_options(&sim_spec) };
    opts.simulate = 1;
    opts.seed = 1;
    opts.seed_given = 1;
    opts.result = &mut result;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_VIOLATION_SAFETY);
    assert_eq!(result.length, 3);
    assert_eq!(result.generated, 3);
    assert_eq!(result.distinct, -1);

    // Limits (checks timeout and memory)
    let endless = write_spec(
        dir.path(),
        "Endless",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1",
        Some("INIT Init\nNEXT Next\n"),
    );
    let mut opts = unsafe { base_options(&endless) };
    opts.timeout = 0.1;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_TIMEOUT);
    opts.timeout = 0.0;
    opts.memory = 50 << 20;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_MEMORY);

    // Lint mode (checks lint field)
    let ok_lint = write_spec(dir.path(), "LintOk", "EXTENDS Naturals\nA == 1 + 2", None);
    let mut opts = unsafe { base_options(&ok_lint) };
    opts.lint = 1;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);

    let bad_lint = write_spec(dir.path(), "LintBad", "A == Missing", None);
    let mut opts = unsafe { base_options(&bad_lint) };
    opts.lint = 1;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_ERROR_PARSE);

    // Format mode (checks fmt field)
    let fmt_spec = write_spec(dir.path(), "Fmt", "VARIABLE x\nInit==x=0", None);
    let mut opts = unsafe { base_options(&fmt_spec) };
    opts.fmt = 1;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);

    // Symbolic mode (checks symbolic, length, length_given fields)
    let sym_spec = write_spec(
        dir.path(),
        "Sym",
        "EXTENDS Integers\nVARIABLE\n  \\* @type: Int;\n  x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 5",
        Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"),
    );
    let mut opts = unsafe { base_options(&sym_spec) };
    opts.symbolic = 1;
    opts.length = 2;
    opts.length_given = 1;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);

    // Typecheck mode (checks typecheck field)
    let tc_spec = write_spec(dir.path(), "Tc", "EXTENDS Integers\n\\* @type: Int => Int;\nInc(n) == n + 1", None);
    let mut opts = unsafe { base_options(&tc_spec) };
    opts.typecheck = 1;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);

    // messages_as_errors (after it, suppress_messages, allow_io, max_set_size, max_set_size_given, dfid, dfid_given, terse, coverage, coverage_given, tool, integers, validate_trace, validate_report, strict, then result)
    let warn_spec = write_spec(
        dir.path(),
        "Warn",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = [i \\in {1} |-> 0]\nNext == x' = [x EXCEPT ![2] = 1]",
        Some("INIT Init\nNEXT Next\n"),
    );
    let code_c = CString::new("2144").unwrap();
    let mut opts = unsafe { base_options(&warn_spec) };
    opts.messages_as_errors = code_c.as_ptr();
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_FAILURE_EVAL);

    // suppress_messages, after messages_as_errors: the warning is not printed
    let mut opts = unsafe { base_options(&warn_spec) };
    opts.suppress_messages = code_c.as_ptr();
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);

    // dfid, the last field before result: -dfid 1 searches no deeper than the initial state, failing
    let mut opts = unsafe { base_options(&warn_spec) };
    opts.dfid_given = 1;
    opts.dfid = 1;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_ERROR);

    // max_set_size: a set of 20 is past a bound of 10
    let big_spec = write_spec(
        dir.path(),
        "Big",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = {}\nNext == x' = {n * 2 : n \\in 1..20}",
        Some("INIT Init\nNEXT Next\n"),
    );
    let mut opts = unsafe { base_options(&big_spec) };
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);
    opts.max_set_size_given = 1;
    opts.max_set_size = 10;
    assert_ne!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);

    // coverage, the last field before result: a bad spec still fails with it
    let mut opts = unsafe { base_options(&big_spec) };
    opts.coverage_given = 1;
    opts.coverage = 1;
    opts.max_set_size_given = 1;
    opts.max_set_size = 10;
    assert_ne!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);

    // tool: the check runs as without it
    let mut opts = unsafe { base_options(&big_spec) };
    opts.tool = 1;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);

    // integers: 2^31 overflows, but for 64 bits
    let wide_spec =
        write_spec(dir.path(), "Wide", "EXTENDS Integers\nVARIABLE x\nInit == x = 2^31\nNext == x' = x", Some("INIT Init\nNEXT Next\n"));
    let mut opts = unsafe { base_options(&wide_spec) };
    assert_ne!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);
    opts.integers = 64;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);

    // validate_trace: a trace the spec has, then one it has not
    let flip_spec =
        write_spec(dir.path(), "Flip", "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x", Some("INIT Init\nNEXT Next\n"));
    let trace = |name: &str, lines: &str| {
        let path = dir.path().join(name);
        std::fs::write(&path, lines).unwrap();
        CString::new(path.to_string_lossy().as_ref()).unwrap()
    };
    let (good, bad) = (trace("good.ndjson", "{\"x\": 0}\n{\"x\": 1}\n{}\n"), trace("bad.ndjson", "{\"x\": 0}\n{\"x\": 0}\n"));
    let mut opts = unsafe { base_options(&flip_spec) };
    opts.validate_trace = good.as_ptr();
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);
    opts.validate_trace = bad.as_ptr();
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_VIOLATION_SAFETY);

    // strict, the last field before result: \E over an empty set binds nothing, its next set unevaluated
    let bound_spec = write_spec(
        dir.path(),
        "Bound",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0 /\\ \\E a \\in {}, b \\in [i \\in {1} |-> {2}][3] : TRUE\nNext == x' = x",
        Some("INIT Init\nNEXT Next\n"),
    );
    let mut opts = unsafe { base_options(&bound_spec) };
    assert_ne!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);
    opts.strict = 1;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);
}

unsafe extern "C" fn native_double(_call: *mut sys::ManyanCall, args: *mut *mut sys::ManyanValue) -> *mut sys::ManyanValue {
    unsafe {
        let x = *args;
        assert_eq!(sys::manyan_kind(x), sys::MANYAN_INT);
        sys::manyan_int(sys::manyan_int_value(x) * 2)
    }
}

unsafe extern "C" fn native_roundtrip(_call: *mut sys::ManyanCall, args: *mut *mut sys::ManyanValue) -> *mut sys::ManyanValue {
    unsafe {
        let a = *args;
        let b = *args.add(1);
        let ka = sys::manyan_string(c"b".as_ptr(), 1);
        let kb = sys::manyan_string(c"a".as_ptr(), 1);
        let names = [ka, kb];
        let vals = [b, a];
        let rec = sys::manyan_record(2, names.as_ptr(), vals.as_ptr());
        assert_eq!(sys::manyan_kind(rec), sys::MANYAN_FUNCTION);
        assert_eq!(sys::manyan_size(rec), 2);
        let fa = sys::manyan_field(rec, c"a".as_ptr());
        assert!(!fa.is_null());
        assert_eq!(sys::manyan_compare(fa, a), 0);
        assert!(sys::manyan_field(rec, c"missing".as_ptr()).is_null());
        assert!(sys::manyan_kept(rec, 0) < 2);
        assert!(!CStr::from_ptr(sys::manyan_print(rec)).to_str().unwrap().is_empty());
        assert!(!CStr::from_ptr(sys::manyan_to_string(rec)).to_str().unwrap().is_empty());
        assert!(!CStr::from_ptr(sys::manyan_class(rec)).to_str().unwrap().is_empty());

        let elems = [a, b, a];
        let set = sys::manyan_set(3, elems.as_ptr());
        assert_eq!(sys::manyan_kind(set), sys::MANYAN_SET);
        let enum_set = sys::manyan_elements(set);
        assert!(!enum_set.is_null());
        assert!(sys::manyan_size(enum_set) >= 1);
        assert!(!sys::manyan_element(enum_set, 0).is_null());

        let tup_elems = [a, b];
        let tup = sys::manyan_tuple(2, tup_elems.as_ptr());
        assert_eq!(sys::manyan_kind(tup), sys::MANYAN_TUPLE);
        assert_eq!(sys::manyan_size(tup), 2);

        let keys = [sys::manyan_int(1)];
        let fvals = [sys::manyan_bool(1)];
        let func = sys::manyan_function(1, keys.as_ptr(), fvals.as_ptr());
        assert_eq!(sys::manyan_kind(func), sys::MANYAN_FUNCTION);
        assert_eq!(sys::manyan_is_true(sys::manyan_value(func, 0)), 1);
        assert_eq!(sys::manyan_int_value(sys::manyan_key(func, 0)), 1);

        let buf = sys::manyan_alloc(16);
        assert!(!buf.is_null());
        rec
    }
}

unsafe extern "C" fn native_lazy_first(call: *mut sys::ManyanCall, _args: *mut *mut sys::ManyanValue) -> *mut sys::ManyanValue {
    unsafe {
        sys::manyan_effect(call);
        sys::manyan_arg(call, 0)
    }
}

unsafe extern "C" fn native_fmt(call: *mut sys::ManyanCall, _args: *mut *mut sys::ManyanValue) -> *mut sys::ManyanValue {
    unsafe {
        let vals = [c"ok".as_ptr()];
        sys::manyan_format(call, c"v=%s".as_ptr(), 1, vals.as_ptr())
    }
}

unsafe extern "C" fn native_apply(call: *mut sys::ManyanCall, args: *mut *mut sys::ManyanValue) -> *mut sys::ManyanValue {
    unsafe {
        let op = *args;
        let x = *args.add(1);
        let xs = [x];
        sys::manyan_apply(call, op, 1, xs.as_ptr())
    }
}

#[test]
fn custom_module_and_native_operators() {
    let _g = LOCK.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(unsafe { sys::manyan_std_init() }, 0);

    let mod_text = c"---- MODULE RustExt ----\nDouble(x) == 0\nRoundtrip(a, b) == 0\nLazyFirst(a, b) == 0\nFmtOk(x) == \"\"\nApply1(Op(_), x) == 0\n====\n";
    assert_eq!(unsafe { sys::manyan_module(c"RustExt".as_ptr(), mod_text.as_ptr()) }, 0);
    assert_eq!(
        unsafe {
            sys::manyan_define(
                c"RustExt".as_ptr(),
                c"Double".as_ptr(),
                1,
                native_double,
                c"public static tlc2.value.impl.IntValue RustExt.Double(tlc2.value.impl.IntValue)".as_ptr(),
            )
        },
        0
    );
    assert_eq!(
        unsafe {
            sys::manyan_define(
                c"RustExt".as_ptr(),
                c"Roundtrip".as_ptr(),
                2,
                native_roundtrip,
                c"public static tlc2.value.impl.Value RustExt.Roundtrip(tlc2.value.impl.Value,tlc2.value.impl.Value)".as_ptr(),
            )
        },
        0
    );
    assert_eq!(
        unsafe {
            sys::manyan_define(
                c"RustExt".as_ptr(),
                c"LazyFirst".as_ptr(),
                sys::MANYAN_LAZY,
                native_lazy_first,
                c"public static tlc2.value.impl.Value RustExt.LazyFirst()".as_ptr(),
            )
        },
        0
    );
    assert_eq!(
        unsafe {
            sys::manyan_define(
                c"RustExt".as_ptr(),
                c"FmtOk".as_ptr(),
                1,
                native_fmt,
                c"public static tlc2.value.impl.StringValue RustExt.FmtOk(tlc2.value.impl.Value)".as_ptr(),
            )
        },
        0
    );
    assert_eq!(
        unsafe {
            sys::manyan_define(
                c"RustExt".as_ptr(),
                c"Apply1".as_ptr(),
                2,
                native_apply,
                c"public static tlc2.value.impl.Value RustExt.Apply1(tlc2.value.impl.Value,tlc2.value.impl.Value)".as_ptr(),
            )
        },
        0
    );

    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        dir.path(),
        "UseExt",
        "EXTENDS Integers, RustExt\nInc(n) == n + 1\nVARIABLE x\nInit == x = Double(21) /\\ Roundtrip(1, 2) = [a |-> 1, b |-> 2] /\\ LazyFirst(7, 1 \\div 0) = 7 /\\ FmtOk(0) = \"v=ok\" /\\ Apply1(Inc, 9) = 10\nNext == x' = x\nInv == x = 42",
        Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"),
    );
    let mut result: sys::ManyanResult = unsafe { std::mem::zeroed() };
    let mut opts = unsafe { base_options(&spec) };
    opts.result = &mut result;
    assert_eq!(unsafe { sys::manyan_check(&opts) }, sys::MANYAN_OK);
    assert_eq!(result.distinct, 1);
    let _: c_int = sys::MANYAN_ERROR;
}
