using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Cactus;

internal sealed class RaickwadeFigureEightDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Cactus/RaickwadeFigureEight.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/raickwade2026graphoperations");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A figure eight formed by two simple cycles has property (P) exactly when at least one cycle has odd order.",
        H("Raickwade’s figure-eight classification"),
        Blocks(
            Describe.Lean(DescribeId.Create("figure-eight-graph"),
                DeclarationHandle.Create(Prefix + "figureEight"),
                H("Two cycles sharing one vertex"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For p,q ≥ 3, identify one vertex of the p-cycle with one vertex of the q-cycle. "
                    + "The remaining vertices form two paths, with no edges between them. The common "
                    + "vertex joins the two endpoints of each path. This is the graph in Section 4.2, item (ii) "
                    + "and Figure 13."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("graph-property-p"),
                DeclarationHandle.Create(Prefix + "HasPropertyP"),
                H("Property (P)"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Property (P) requires a single invertible real symmetric matrix A indexed by the "
                    + "vertices. For distinct vertices i and j, A(i,j) is nonzero exactly when ij is "
                    + "an edge. The diagonal of A is free, and every diagonal entry of its inverse is zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raickwade-figure-eight-problem-4-9"),
                DeclarationHandle.Create(Prefix + "figureEight_hasPropertyP_iff"),
                H("Problem 4.9"), StatementSource.FromAuthor(Classification()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The central cofactor is the product of the two cut-path determinants. It vanishes "
                        + "because the corresponding entry of the inverse is zero. If both path blocks were "
                        + "singular, a nonzero linear combination of their independent kernel vectors could "
                        + "also kill the row at the common vertex. This would contradict invertibility.")),
                    Paragraph(Text(
                        "Pivoting on the invertible path block identifies the other inverse block with the "
                        + "inverse of the Schur complement. Its zero entry at the shared vertex kills the "
                        + "correction to the pivot inverse. The pivot path therefore has zero inverse diagonal. "
                        + "The principal minors force its order to be even, so its original cycle is odd.")),
                    Paragraph(Text(
                        "Conversely, deleting the common vertex of an odd cycle leaves an even path. "
                        + "Choose witnesses for that path and for the other cycle. Couple the path endpoints "
                        + "to the common vertex and adjust its free diagonal entry so the Schur complement "
                        + "equals the cycle witness. This preserves the exact off-diagonal pattern and the "
                        + "zero inverse diagonal. Either cycle can supply the even path."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("raickwade-figure-eight-property-p"),
                    ResolutionKind.Proved)))));

    private static Formula Classification()
    {
        Formula p = F.Id("p"), q = F.Id("q");
        Formula Apply(string name, params Formula[] args) =>
            new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
        return Disp(Seq(Forall, Sp, p, Comma, q, Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")),
            Comma, Sp, D(3), Sp, Leq, Sp, p, Sp, Land, Sp, D(3), Sp, Leq, Sp, q,
            Sp, Implies, Sp, Open, Apply("HasPropertyP", Apply("figureEight", p, q)),
            Sp, Iff, Sp, Apply("Odd", p), Sp, Lor, Sp, Apply("Odd", q), Close));
    }
}
