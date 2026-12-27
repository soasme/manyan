//! `manyan`'s tlasm command line over the library, the only part that prints.

use std::io::{self, Write};

use super::{Error, Event, Mode, Project};

const USAGE: &str = "usage: manyan -add [-dev] URL[@TAG] | DIR | -remove NAME | -lock [-locked] | -sync [-locked | -frozen] | -test";
const ERROR: u8 = 255;

fn print(event: &Event) {
    let _ = writeln!(io::stdout(), "{event}");
}

/// None for a command line that is not one.
fn run(args: &[String]) -> Option<Result<(), Error>> {
    let (verb, rest) = args.split_first()?;
    let rest: Vec<&str> = rest.iter().map(String::as_str).collect();
    let here = || Project::find("");
    Some(match (verb.as_str(), &rest[..]) {
        ("-add", [given]) => Project::find_or_new("").and_then(|p| p.add(given, false, &mut print)),
        ("-add", ["-dev", given]) => Project::find_or_new("").and_then(|p| p.add(given, true, &mut print)),
        ("-remove", [name]) => here().and_then(|p| p.remove(name, &mut print)),
        ("-lock", []) => here().and_then(|p| p.lock(false, &mut print)),
        ("-lock", ["-locked"]) => here().and_then(|p| p.lock(true, &mut print)),
        ("-sync", []) => here().and_then(|p| p.sync(Mode::Update, &mut print)),
        ("-sync", ["-locked"]) => here().and_then(|p| p.sync(Mode::Locked, &mut print)),
        ("-sync", ["-frozen"]) => here().and_then(|p| p.sync(Mode::Frozen, &mut print)),
        _ => return None,
    })
}

/// Runs a tlasm command line, `-add`, `-remove`, `-lock` or `-sync` and what
/// follows it, in the current directory, and gives the exit status `manyan`
/// would, with its output.
pub fn command<I: IntoIterator<Item = S>, S: AsRef<str>>(args: I) -> u8 {
    let args: Vec<String> = args.into_iter().map(|a| a.as_ref().to_owned()).collect();
    let line = match run(&args) {
        Some(Ok(())) => return 0,
        Some(Err(e)) => e.to_string(),
        None => USAGE.to_owned(),
    };
    let _ = writeln!(io::stderr(), "{line}");
    ERROR
}
