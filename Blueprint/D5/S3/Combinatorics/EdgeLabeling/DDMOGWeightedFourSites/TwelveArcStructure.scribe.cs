using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites;

internal sealed class DDMOGWeightedFourSitesTwelveArcStructureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A four-site ornament at the twelve-arc bound has twelve active vertices. "
        + "Its successor permutation has one of three cycle types.",
        H("The twelve-arc case of the original four-site weighted join"),
        Blocks(Describe.Lean(
            DescribeId.Create("ddmog-four-site-twelve-arc-structure"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcStructure"
                + ".twelve_arc_structure"),
            H("Degree saturation, signed site triples, and the remaining cycle types"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality")),
            Blocks(
                Paragraph(Text("Let G and H be digraphs on arbitrary finite vertex types V and W, with "
                    + "integer labels g and h. Here C is the saturated structure on the original "
                    + "active subtype defined in Lean, and its cycle type is a multiset of lengths.")),
                Paragraph(Text("In Question 1.11 of arXiv:2611.10196v1, the original unshifted "
                    + "attachment balances the label sums of the two signs at each occupied site. "
                    + "Each site needs at least three nonzero-weight vertices, each with a positive "
                    + "indegree and outdegree. Both degree sums equal the arc count. At the "
                    + "twelve-arc bound there are exactly three active vertices per site, each "
                    + "with one incoming and one outgoing arc. All other vertices are isolated.")),
                Paragraph(Text("At each site the two majority labels sum to the minority label. "
                    + "Each original label exceeds the base order, so the minority label exceeds "
                    + "either majority label by more than the base order. This argument uses the "
                    + "original labels even when their restriction to the active vertices has gaps.")),
                Paragraph(Text("A step by two along the successor changes the label by the negative "
                    + "of the intervening weight. Its magnitude is at most the base order. In a "
                    + "directed square the two vertices reached by such a step have opposite weights, "
                    + "which violates the site separation.")),
                Paragraph(Text("If every step-by-two orbit has three vertices, each orbit has label "
                    + "diameter at most the base order and its weights sum to zero. The four "
                    + "minority weights also sum to zero, so three of them cannot occupy an entire "
                    + "orbit. Pick a majority vertex in the orbit with largest minimum label. "
                    + "Its minority partner would need a label larger than that minimum plus the "
                    + "base order, contradicting the diameter bound in the partner's orbit.")),
                Paragraph(Text("The remaining cycle partitions are (12), (3, 9), and (5, 7). "
                    + "Their feasibility and the proposed universal lower bound of thirteen "
                    + "internal arcs remain open in Lean."))),
            DescribeRole.Theorem))));

    private static Formula Statement() => Disp(Seq(
        Call("IsDDMLabeling", F.Id("G"), F.Id("g")), Sp, Land, Sp,
        Call("UnshiftedAttachment", D(4), F.Id("G"), F.Id("g"), F.Id("H"), F.Id("h")),
        Sp, Land, Sp, Call("edgeCount", F.Id("H")), Sp, Le, Sp, D(1, 2),
        Sp, Implies, Sp, Call("edgeCount", F.Id("H")), Sp, Eq, Sp, D(1, 2), Sp, Land, Sp,
        Exists, Sp, F.Id("C"), Sp, Colon, Sp,
        Call("TwelveArcStructure", Card(F.Id("V")), F.Id("H"), F.Id("h")), Comma, Sp,
        Call("cycleType", F.Id("C")), Sp, InMacro, Sp,
        OpenBrace, OpenBrace, D(1, 2), CloseBrace, Comma, Sp,
        OpenBrace, D(3), Comma, Sp, D(9), CloseBrace, Comma, Sp,
        OpenBrace, D(5), Comma, Sp, D(7), CloseBrace, CloseBrace));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Card(Formula vertices) => Seq(Bar, vertices, Bar);
}
