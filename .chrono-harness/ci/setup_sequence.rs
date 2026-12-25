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

pub open spec fn matches_at(bytes: &[u8], pos: int, marker: &[u8]) -> bool {
    0 <= pos && pos + marker.len() <= bytes.len()
        && forall|j: int| 0 <= j < marker.len() ==> bytes@[pos + j] == marker@[j]
}

/// Match the full delimiter at the requested offset, including the final LF.
const fn at(bytes: &[u8], offset: usize, marker: &[u8]) -> (ok: bool)
    ensures ok == matches_at(bytes, offset as int, marker),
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

/// Return the first line boundary of the project section, or the file length.
/// A later duplicate heading must never reset the byte budget.
pub const fn project_start(bytes: &[u8], marker: &[u8]) -> (pos: usize)
    ensures
        pos <= bytes.len(),
        pos < bytes.len() ==> matches_at(bytes, pos as int, marker),
        forall|k: int| 0 <= k < pos ==> !matches_at(bytes, k, marker),
{
    let mut i = 0;
    while i < bytes.len()
        invariant
            i <= bytes.len(),
            forall|k: int| 0 <= k < i ==> !matches_at(bytes, k, marker),
        decreases bytes.len() - i,
    {
        if at(bytes, i, marker) { return i; }
        i += 1;
    }
    i
}

/// Require two nonempty sections and charge only the project suffix, including
/// the heading and final LF. Both split and end delimiters begin with an LF.
pub const fn root_guide(bytes: &[u8], begin: &[u8], split: &[u8], end: &[u8]) -> (ok: bool)
    ensures ok == (matches_at(bytes, 0, begin)
        && matches_at(bytes, bytes.len() - end.len(), end)
        && exists|p: int| begin.len() < p && p + split.len() + end.len() < bytes.len()
            && bytes.len() - end.len() - p <= 32768
            && matches_at(bytes, p, split)
            && (forall|k: int| 0 <= k < p ==> !matches_at(bytes, k, split))),
{
    let pos = project_start(bytes, split);
    pos > begin.len()
        && pos < bytes.len()
        && bytes.len() - pos > end.len()
        && bytes.len() - pos - end.len() > split.len()
        && bytes.len() - pos - end.len() <= 32 * 1024
        && at(bytes, 0, begin)
        && at(bytes, bytes.len() - end.len(), end)
}
}
