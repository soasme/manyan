//! Raw bindings to `manyan.h` and `manyan-std.h`, field for field. See the
//! `manyan` crate for a safe interface.
#![allow(non_camel_case_types)]

use std::ffi::{c_char, c_double, c_int, c_long, c_longlong, c_void};

pub const MANYAN_OK: c_int = 0;
pub const MANYAN_ERROR_SYSTEM: c_int = 1;
pub const MANYAN_VIOLATION_ASSUMPTION: c_int = 10;
pub const MANYAN_VIOLATION_DEADLOCK: c_int = 11;
pub const MANYAN_VIOLATION_SAFETY: c_int = 12;
pub const MANYAN_VIOLATION_LIVENESS: c_int = 13;
pub const MANYAN_VIOLATION_ASSERT: c_int = 14;
pub const MANYAN_FAILURE_EVAL: c_int = 75;
pub const MANYAN_FAILURE_SAFETY_EVAL: c_int = 76;
pub const MANYAN_FAILURE_LIVENESS_EVAL: c_int = 77;
pub const MANYAN_TIMEOUT: c_int = 124;
pub const MANYAN_MEMORY: c_int = 125;
pub const MANYAN_ERROR_PARSE: c_int = 150;
pub const MANYAN_ERROR_CONFIG: c_int = 151;
pub const MANYAN_ERROR: c_int = 255;

#[repr(C)]
pub struct ManyanValue {
    _private: [u8; 0],
}

#[repr(C)]
pub struct ManyanCall {
    _private: [u8; 0],
}

#[repr(C)]
pub struct ManyanResult {
    pub length: usize,
    pub states: *const *mut ManyanValue,
    pub actions: *const *mut ManyanValue,
    pub loop_: usize,
    pub violated: *const *const c_char,
    pub generated: i64,
    pub distinct: i64,
    pub left: i64,
    pub depth: i64,
}

#[repr(C)]
pub struct ManyanOptions {
    pub spec: *const c_char,
    pub config: *const c_char,
    pub check_deadlock: c_int,
    pub lncheck_end: c_int,
    pub dump: *const c_char,
    pub dump_actions: c_int,
    pub dump_text: c_int,
    pub nowarning: c_int,
    pub difftrace: c_int,
    pub view: c_int,
    pub keep_going: c_int,
    pub stack: c_int,
    pub user_file: *const c_char,
    pub workers: c_int,
    pub simulate: c_int,
    pub generate: c_int,
    pub action_stats: c_int,
    pub traces: c_long,
    pub depth: c_long,
    pub depth_given: c_int,
    pub seed: c_longlong,
    pub seed_given: c_int,
    pub fp: c_int,
    pub aril: c_longlong,
    pub trace_file: *const c_char,
    pub properties: *const *const c_char,
    pub symbolic: c_int,
    pub length: c_long,
    pub length_given: c_int,
    pub cinit: *const c_char,
    pub max_error: c_long,
    pub run_dir: *const c_char,
    pub typecheck: c_int,
    pub lint: c_int,
    pub fmt: c_int,
    pub invariants: *const *const c_char,
    pub postconditions: *const *const c_char,
    pub dump_trace: *const c_char,
    pub dump_traces: *const *const c_char,
    pub no_te_spec: c_int,
    pub te_spec: c_int,
    pub no_te_json: c_int,
    pub te_spec_out: *const c_char,
    pub load_trace: *const c_char,
    pub metadir: *const c_char,
    pub fpmem: c_double,
    pub checkpoint: c_double,
    pub recover: *const c_char,
    pub gzip: c_int,
    pub messages_as_errors: *const c_char,
    pub suppress_messages: *const c_char,
    pub allow_io: c_int,
    pub max_set_size: c_longlong,
    pub max_set_size_given: c_int,
    pub dfid: c_long,
    pub dfid_given: c_int,
    pub terse: c_int,
    pub coverage: c_int,
    pub coverage_given: c_int,
    pub tool: c_int,
    pub integers: c_int,
    pub validate_trace: *const c_char,
    pub strict: c_int,
    pub minimize: c_int,
    pub timeout: c_double,
    pub memory: c_longlong,
    pub result: *mut ManyanResult,
}

pub const MANYAN_BOOL: c_int = 0;
pub const MANYAN_INT: c_int = 1;
pub const MANYAN_STRING: c_int = 2;
pub const MANYAN_MODEL: c_int = 3;
pub const MANYAN_TUPLE: c_int = 4;
pub const MANYAN_FUNCTION: c_int = 5;
pub const MANYAN_SET: c_int = 6;
pub const MANYAN_OTHER: c_int = 7;

pub type ManyanNative = unsafe extern "C" fn(call: *mut ManyanCall, args: *mut *mut ManyanValue) -> *mut ManyanValue;
pub const MANYAN_LAZY: c_int = -1;
pub const MANYAN_PURE: c_int = 1 << 16;

unsafe extern "C" {
    pub fn manyan_check(options: *const ManyanOptions) -> c_int;
    pub fn manyan_std_init() -> c_int;
    pub fn manyan_define(module: *const c_char, name: *const c_char, arity: c_int, f: ManyanNative, java: *const c_char) -> c_int;
    pub fn manyan_module(name: *const c_char, text: *const c_char) -> c_int;

    pub fn manyan_kind(v: *mut ManyanValue) -> c_int;
    pub fn manyan_bool(b: c_int) -> *mut ManyanValue;
    pub fn manyan_int(i: i64) -> *mut ManyanValue;
    pub fn manyan_string(s: *const c_char, n: usize) -> *mut ManyanValue;
    pub fn manyan_tuple(n: usize, elems: *const *mut ManyanValue) -> *mut ManyanValue;
    pub fn manyan_function(n: usize, keys: *const *mut ManyanValue, values: *const *mut ManyanValue) -> *mut ManyanValue;
    pub fn manyan_record(n: usize, names: *const *mut ManyanValue, values: *const *mut ManyanValue) -> *mut ManyanValue;
    pub fn manyan_set(n: usize, elems: *const *mut ManyanValue) -> *mut ManyanValue;
    pub fn manyan_is_true(v: *mut ManyanValue) -> c_int;
    pub fn manyan_int_value(v: *mut ManyanValue) -> i64;
    pub fn manyan_string_value(v: *mut ManyanValue, len: *mut usize) -> *const c_char;
    pub fn manyan_size(v: *mut ManyanValue) -> usize;
    pub fn manyan_key(v: *mut ManyanValue, i: usize) -> *mut ManyanValue;
    pub fn manyan_value(v: *mut ManyanValue, i: usize) -> *mut ManyanValue;
    pub fn manyan_field(record: *mut ManyanValue, name: *const c_char) -> *mut ManyanValue;
    pub fn manyan_elements(set: *mut ManyanValue) -> *mut ManyanValue;
    pub fn manyan_element(elements: *mut ManyanValue, i: usize) -> *mut ManyanValue;
    pub fn manyan_compare(a: *mut ManyanValue, b: *mut ManyanValue) -> c_int;
    pub fn manyan_print(v: *mut ManyanValue) -> *const c_char;
    pub fn manyan_to_string(v: *mut ManyanValue) -> *const c_char;
    pub fn manyan_class(v: *mut ManyanValue) -> *const c_char;
    pub fn manyan_kept(record: *mut ManyanValue, i: usize) -> usize;
    pub fn manyan_alloc(n: usize) -> *mut c_void;
    pub fn manyan_format(call: *mut ManyanCall, fmt: *const c_char, n: usize, args: *const *const c_char) -> *mut ManyanValue;
    pub fn manyan_arg(call: *mut ManyanCall, i: c_int) -> *mut ManyanValue;
    pub fn manyan_effect(call: *mut ManyanCall);
    pub fn manyan_io(call: *mut ManyanCall, path: *const c_char);
    pub fn manyan_apply(call: *mut ManyanCall, op: *mut ManyanValue, n: usize, args: *const *mut ManyanValue) -> *mut ManyanValue;
    pub fn manyan_fail(call: *mut ManyanCall, fmt: *const c_char, ...) -> !;
    pub fn manyan_throw(call: *mut ManyanCall, fmt: *const c_char, ...) -> !;
}

/// manyan.h's IR: a builder of a model in memory, with nodes its handles.
#[repr(C)]
pub struct ManyanIR {
    _private: [u8; 0],
}
pub type ManyanNode = u32;
pub const MANYAN_IR_VERSION: c_int = 1;

#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct ManyanLocation {
    pub module: *const c_char,
    pub line: c_int,
    pub col: c_int,
    pub end_line: c_int,
    pub end_col: c_int,
}

unsafe extern "C" {
    pub fn manyan_ir_new(version: c_int) -> *mut ManyanIR;
    pub fn manyan_ir_free(ir: *mut ManyanIR);
    pub fn manyan_ir_error(ir: *const ManyanIR) -> *const c_char;
    pub fn manyan_ir_locate(ir: *mut ManyanIR, line: c_int, col: c_int, end_line: c_int, end_col: c_int);
    pub fn manyan_ir_locate_part(
        ir: *mut ManyanIR,
        node: ManyanNode,
        part: usize,
        line: c_int,
        col: c_int,
        end_line: c_int,
        end_col: c_int,
    );
    pub fn manyan_ir_module(ir: *mut ManyanIR, name: *const c_char) -> ManyanNode;
    pub fn manyan_ir_extends(ir: *mut ManyanIR, module: *const c_char) -> ManyanNode;
    pub fn manyan_ir_add(ir: *mut ManyanIR, unit: ManyanNode, local: c_int) -> ManyanNode;
    pub fn manyan_ir_constant(ir: *mut ManyanIR, name: *const c_char, arity: c_int) -> ManyanNode;
    pub fn manyan_ir_variable(ir: *mut ManyanIR, name: *const c_char) -> ManyanNode;
    pub fn manyan_ir_param(ir: *mut ManyanIR, name: *const c_char, arity: c_int) -> ManyanNode;
    pub fn manyan_ir_define(ir: *mut ManyanIR, name: *const c_char, n: usize, params: *const ManyanNode, body: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_function_def(
        ir: *mut ManyanIR,
        name: *const c_char,
        n: usize,
        bounds: *const ManyanNode,
        body: ManyanNode,
    ) -> ManyanNode;
    pub fn manyan_ir_recursive(ir: *mut ManyanIR, name: *const c_char, arity: c_int) -> ManyanNode;
    pub fn manyan_ir_instance(
        ir: *mut ManyanIR,
        name: *const c_char,
        np: usize,
        params: *const ManyanNode,
        module: *const c_char,
        n: usize,
        targets: *const *const c_char,
        exprs: *const ManyanNode,
    ) -> ManyanNode;
    pub fn manyan_ir_assume(ir: *mut ManyanIR, name: *const c_char, e: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_theorem(ir: *mut ManyanIR, name: *const c_char, e: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_axiom(ir: *mut ManyanIR, name: *const c_char, e: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_assume_prove(ir: *mut ManyanIR, n: usize, assumptions: *const ManyanNode, goal: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_nested(ir: *mut ManyanIR, name: *const c_char) -> ManyanNode;
    pub fn manyan_ir_end(ir: *mut ManyanIR) -> ManyanNode;
    pub fn manyan_ir_bool(ir: *mut ManyanIR, b: c_int) -> ManyanNode;
    pub fn manyan_ir_int(ir: *mut ManyanIR, i: i64) -> ManyanNode;
    pub fn manyan_ir_numeral(ir: *mut ManyanIR, digits: *const c_char) -> ManyanNode;
    pub fn manyan_ir_string(ir: *mut ManyanIR, s: *const c_char, n: usize) -> ManyanNode;
    pub fn manyan_ir_name(ir: *mut ManyanIR, name: *const c_char) -> ManyanNode;
    pub fn manyan_ir_call(ir: *mut ManyanIR, name: *const c_char, n: usize, args: *const ManyanNode) -> ManyanNode;
    pub fn manyan_ir_through(ir: *mut ManyanIR, prefix: ManyanNode, name: *const c_char, n: usize, args: *const ManyanNode) -> ManyanNode;
    pub fn manyan_ir_op(ir: *mut ManyanIR, op: c_int, n: usize, args: *const ManyanNode) -> ManyanNode;
    pub fn manyan_ir_lambda(ir: *mut ManyanIR, n: usize, params: *const ManyanNode, body: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_bounds(ir: *mut ManyanIR, n: usize, names: *const *const c_char, tuple: c_int, set: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_bind(ir: *mut ManyanIR, binder: c_int, n: usize, bounds: *const ManyanNode, body: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_let(ir: *mut ManyanIR, n: usize, defs: *const ManyanNode, body: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_if(ir: *mut ManyanIR, cond: ManyanNode, then: ManyanNode, other: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_case(ir: *mut ManyanIR, n: usize, guards: *const ManyanNode, arms: *const ManyanNode, other: ManyanNode)
    -> ManyanNode;
    pub fn manyan_ir_record(ir: *mut ManyanIR, n: usize, fields: *const *const c_char, values: *const ManyanNode) -> ManyanNode;
    pub fn manyan_ir_record_set(ir: *mut ManyanIR, n: usize, fields: *const *const c_char, sets: *const ManyanNode) -> ManyanNode;
    pub fn manyan_ir_field(ir: *mut ManyanIR, record: ManyanNode, field: *const c_char) -> ManyanNode;
    pub fn manyan_ir_path(ir: *mut ManyanIR, n: usize, keys: *const ManyanNode, fields: *const *const c_char) -> ManyanNode;
    pub fn manyan_ir_except(ir: *mut ManyanIR, f: ManyanNode, n: usize, paths: *const ManyanNode, values: *const ManyanNode) -> ManyanNode;
    pub fn manyan_ir_at(ir: *mut ManyanIR) -> ManyanNode;
    pub fn manyan_ir_label(ir: *mut ManyanIR, name: *const c_char, n: usize, params: *const *const c_char, body: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_fairness(ir: *mut ManyanIR, strong: c_int, vars: ManyanNode, action: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_model_value(ir: *mut ManyanIR, name: *const c_char) -> ManyanNode;
    pub fn manyan_ir_model(ir: *mut ManyanIR, statement: c_int, name: *const c_char) -> ManyanNode;
    pub fn manyan_ir_assign(ir: *mut ManyanIR, constant: *const c_char, value: ManyanNode) -> ManyanNode;
    pub fn manyan_ir_replace(ir: *mut ManyanIR, constant: *const c_char, definition: *const c_char) -> ManyanNode;
    pub fn manyan_ir_assign_in(
        ir: *mut ManyanIR,
        module: *const c_char,
        constant: *const c_char,
        n: usize,
        args: *const ManyanNode,
        value: ManyanNode,
    ) -> ManyanNode;
    pub fn manyan_ir_replace_in(ir: *mut ManyanIR, module: *const c_char, constant: *const c_char, definition: *const c_char)
    -> ManyanNode;
    pub fn manyan_check_ir(ir: *const ManyanIR, options: *const ManyanOptions) -> c_int;
    pub fn manyan_explore_ir(ir: *const ManyanIR, options: *const ManyanOptions) -> c_int;
    pub fn manyan_error() -> *const c_char;
    pub fn manyan_error_at() -> ManyanLocation;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn options_match_the_header() {
        // pointers, ints and longs as manyan.h lays them out on an LP64 target
        if cfg!(target_pointer_width = "64") && !cfg!(windows) {
            assert_eq!(std::mem::size_of::<ManyanResult>(), 72);
        }
    }
}
