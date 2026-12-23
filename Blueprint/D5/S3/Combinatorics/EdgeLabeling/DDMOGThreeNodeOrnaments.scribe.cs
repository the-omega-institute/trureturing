using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGThreeNodeOrnamentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum lengths for a three-node ornament with one, two or three directed cycles are twelve, six and four.",
        H("Least cycle lengths for three-node ornaments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ddmog-three-node-minimum-lengths"),
                DeclarationHandle.Create("D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments.threeNode_minimum_lengths"),
                H("Minimum common cycle lengths with three attachment nodes"),
                StatementSource.FromAuthor(Disp(And(Least(D(1), D(1, 2)),
                    And(Least(D(2), D(6)), Least(D(3), D(4)))))),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
                Blocks(
                    Paragraph(Text("Question 1.10 asks for the least length of p disjoint directed cycles "
                        + "forming an s-node ornament. This statement takes s equal to three "
                        + "under the unshifted weighted sum of Definitions 1.4 and 1.5. "
                        + "The set ThreeNodeLengths(p) contains the common lengths of such an "
                        + "ornament over some base order.")),
                    Paragraph(Text("For a base of order n, an offset labels a cycle vertex by n plus "
                        + "that offset. At each vertex the predecessor offset minus the successor "
                        + "offset is the internal weight. Its magnitude is the base label. Positive "
                        + "weight sends an arc to that base node, and negative weight receives an "
                        + "arc from it. Each of the three base labels has equal shifted-label "
                        + "sums on the two sides.")),
                    Paragraph(Text("Every magnitude group needs at least three vertices, since a group "
                        + "with one on each side would repeat a label. The total internal weight "
                        + "is zero along each cycle. Together with equality of the shifted-label "
                        + "sums, these constraints force any candidate of size at most eleven to "
                        + "have exactly eleven vertices and base order four. Its magnitudes are "
                        + "either 1, 2, 3 or 1, 3, 4 and its group sizes are 3, 3 and 5. "
                        + "A complete finite check excludes both magnitude sets for the remaining "
                        + "single cycle. Thus there are at least twelve ornament vertices.")),
                    Paragraph(Text("The one-cycle offsets in cyclic order are "
                        + "(1, 2, 3, 5, 8, 10, 11, 12, 6, 9, 4, 7). "
                        + "The two cycles use (1, 3, 5, 6, 4, 2) and (7, 8, 10, 12, 11, 9). "
                        + "The three cycles use (1, 3, 2, 4), (5, 10, 7, 12) and (8, 6, 11, 9). "
                        + "For each active magnitude, the two signs have equal counts and sums. "
                        + "The witnesses therefore balance on every base order at least five, "
                        + "four and three, respectively."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-three-node-ornaments"),
                    ResolutionKind.Proved)))));

    private static Formula Least(Formula cycles, Formula length) =>
        Call("IsLeast", Call("ThreeNodeLengths", cycles), length);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
}
