use super::*;

verus! {
/// A mise setup installs tools first and refreshes the rules only when selected.
pub fn setup_sequence(commands: &[String], instructions: bool) -> (accepted: bool)
    ensures accepted == (commands.len() == (if instructions { 3usize } else { 2usize })
        && commands@[0]@ == "sh .chrono-harness/install-tools.sh"@
        && (!instructions || commands@[1]@ == "mise exec -- chrono-instructions sync-rules --host-root ."@)
        && commands@[commands@.len() - 1]@ == "sh .chrono-harness/setup-maintenance.sh"@),
{
    if commands.len() != (if instructions { 3usize } else { 2usize }) { return false; }
    commands[0].as_str() == "sh .chrono-harness/install-tools.sh" && (!instructions
        || commands[1].as_str() == "mise exec -- chrono-instructions sync-rules --host-root .")
        && commands[commands.len() - 1].as_str() == "sh .chrono-harness/setup-maintenance.sh"
}

}
