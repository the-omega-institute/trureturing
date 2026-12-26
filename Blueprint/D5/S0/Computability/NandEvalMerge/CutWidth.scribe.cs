using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.NandEvalMerge;

internal sealed class CutWidthDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/NandEvalMerge/CutWidth";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "From a well-formed start state on which every parent link already joins wires with equal values in a locally Boolean sixteen-element NAND algebra, merge calls with at most two cut wires keep those values constant on classes, so runs from the three-input initial table that begin with the distributive-law netlist and use only such calls never merge its two sides.",
        H("Cuts of two wires are incomplete"),
        Blocks(
            Paragraph(Text("The algebra M has sixteen elements: 0, 1, the seven points of the Fano plane and their "
                + "complements, with lines {1,2,3}, {1,4,5}, {1,6,7}, {2,4,6}, {2,5,7}, {3,4,7}, {3,5,6}. Its "
                + "NAND satisfies 0|x = 1, 1|x = x', x|x = x' and x|x' = 1, and for distinct points a and b "
                + "with third collinear point c: a|b = 1, a|b' = b'|a = a' and a'|b' = c'. Points are numbered "
                + "1 to 7 here, while the Lean source numbers them from 0: point k is pt(k-1).")),
            Paragraph(Text("For each line, the block of 0, 1, its three points and their complements is closed "
                + "under NAND and isomorphic to the NAND algebra of Bool x Bool x Bool, the three points being "
                + "the atoms; any two elements of M lie in a common block. These finitely many facts are "
                + "checked by kernel evaluation.")),
            Paragraph(Text("semM(s,env,w) evaluates the wire table in M: the constants are 0 and 1, input i is "
                + "env(i), and a gate is the NAND of M of its inputs. MSound(s) says that every parent link "
                + "joins two wires with equal values in M under every assignment env. cutBound(2,t) says that "
                + "the step t is a posit or a merge call with at most two cut wires.")),
            Describe.Lean(
                DescribeId.Create("nand-eval-merge-msound-init"),
                DeclarationHandle.Create(Module + ".msound_init"),
                H("The initial table preserves values in M"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every number n of inputs, every parent link of the initial table "
                    + "is a self-link, so MSound holds for it."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nand-eval-merge-run-sound-m"),
                DeclarationHandle.Create(Module + ".run_sound_M"),
                H("Two-wire cuts are sound in M"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Under either rule, let s be well formed with MSound(s), and let a run of "
                        + "steps all satisfying cutBound(2) return s'. Then MSound(s') holds, any two wires "
                        + "with find(s',u) = find(s',v) have equal values in M under every assignment, and "
                        + "every wire w below the size of s has the same value in s' as in s. There is no "
                        + "condition on the posits, the number of steps, the pairs or the cones.")),
                    Paragraph(Text("Fix env and a merge call. The values of its at most two cut classes lie in "
                        + "a common block. For each of the three coordinates i of the block, the lane m_i is "
                        + "the truth-table row whose bit j is coordinate i of the value of the j-th cut class. "
                        + "By the seeded cone invariant, every class holding a word w has its value in the "
                        + "block, coordinate i of the value equals bit m_i of w, and bit m_i of the mask is "
                        + "zero: the block is closed under NAND and NAND acts coordinatewise, and two words "
                        + "of one class agree at every lane. A passing pair therefore has the same three "
                        + "coordinates and equal values. Merging it keeps every parent link sound in M."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nand-eval-merge-netlist-separated"),
                DeclarationHandle.Create(Module + ".netlist_separated"),
                H("The distributive law needs a three-wire cut"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On the inputs x, y, z the netlist builds wire 9 = x and (y or z), wire "
                        + "16 = (x and y) or (x and z) and wire 24 = not((9 implies 16) implies not(16 implies "
                        + "9)), with not p = p|p, p and q = not(p|q), p or q = (not p)|(not q) and p implies "
                        + "q = p|(not q). Under either rule, every run from the initial table on three inputs that "
                        + "begins with exactly the netlist steps and whose later steps all satisfy cutBound(2) ends with wires 9 and 16 in different classes "
                        + "and wire 24 outside the class of wire 1, although 9 and 16 compute the same Boolean "
                        + "function and 24 is a Boolean tautology. The statement covers only runs of this form; the "
                        + "previous theorem holds for every well-formed start state with MSound.")),
                    Paragraph(Text("Send x, y, z to the points 4, 1, 2, which are not collinear. Then y or z "
                        + "is the complement of 3, wire 9 has value 4, x and y and x and z are 0, wire 16 has "
                        + "value 0, and wire 24 has the complement of 4 as its value, which is not 1. "
                        + "Values in M are constant on classes by the previous theorem.")),
                    Paragraph(Text("The bound is sharp: a kernel-checked example in the module, not a registered "
                        + "theorem, shows that one "
                        + "single-write call on the cut x, y, z with the whole netlist as cone merges 9 with "
                        + "16 and 24 with 1."))),
                DescribeRole.Theorem))));
}
