use super::*;

verus! {
/// A mise setup installs tools first and refreshes the rules only when selected.
pub fn setup_sequence(commands: &[String], instructions: bool) -> (accepted: bool)
    ensures accepted == (commands.len() == (if instructions { 3usize } else { 2usize })
        && commands@[0]@ == "sh .chrono-harness/install-tools.sh"@
        && (!instructions || commands@[1]@ == "mise exec -- chrono-instructions generate --host-root ."@)
        && commands@[commands@.len() - 1]@ == "sh .chrono-harness/setup-maintenance.sh"@),
{
    if commands.len() != (if instructions { 3usize } else { 2usize }) { return false; }
    commands[0].as_str() == "sh .chrono-harness/install-tools.sh" && (!instructions
        || commands[1].as_str() == "mise exec -- chrono-instructions generate --host-root .")
        && commands[commands.len() - 1].as_str() == "sh .chrono-harness/setup-maintenance.sh"
}

/// Match the full delimiter at the requested offset, including the final LF.
const fn at(bytes: &[u8], offset: usize, marker: &[u8]) -> (ok: bool)
    ensures ok == (offset + marker.len() <= bytes.len()
        && forall|j: int| 0 <= j < marker.len() ==> bytes@[offset + j] == marker@[j]),
{
    if offset > bytes.len() || marker.len() > bytes.len() - offset { return false; }
    let mut i = 0;
    while i < marker.len()
        invariant
            offset + marker.len() <= bytes.len(),
            i <= marker.len(),
            forall|j: int| 0 <= j < i ==> bytes@[offset + j] == marker@[j],
        decreases marker.len() - i,
    {
        if bytes[offset + i] != marker[i] { return false; }
        i += 1;
    }
    true
}

/// The whole file belongs to the generator. Keep space for a nonempty body.
pub const fn root_guide(bytes: &[u8], begin: &[u8], end: &[u8]) -> (ok: bool)
    ensures ok == (bytes.len() <= 32768
        && begin.len() + end.len() < bytes.len()
        && (forall|i: int| 0 <= i < begin.len() ==> bytes@[i] == begin@[i])
        && (forall|i: int| 0 <= i < end.len() ==>
            bytes@[bytes.len() - end.len() + i] == end@[i])),
{
    bytes.len() <= 32 * 1024
        && bytes.len() > begin.len()
        && bytes.len() - begin.len() > end.len()
        && at(bytes, 0, begin)
        && at(bytes, bytes.len() - end.len(), end)
}
}
