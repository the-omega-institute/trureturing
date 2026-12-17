using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Representability;

internal sealed class BercziSingletonColoringDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/berczi2026coherentcolorings");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rank-six simple binary matroid has separately two-colorable singleton deletions and no coherent two-coloring.",
        H("Coherent Two-Coloring of Simple Binary Matroids"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("berczi-singleton-coloring-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The two-color singleton implication"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For every finite ground set and every finite-dimensional family of distinct nonzero "
                    + "columns over the field of two elements, choose distinct marks x and y. If each "
                    + "singleton deletion has a partition into two linearly independent classes, the claim "
                    + "asks for a partition of the entire ground set whose two classes are linearly independent "
                    + "after either erasure. A finite binary representation can use coordinates in its "
                    + "column span. For coincident marks, the single deletion coloring suffices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("berczi-singleton-coloring-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("A rank-six refutation"),
                StatementSource.FromAuthor(FormulaDsl.Disp(new Formula.Not(FormulaDsl.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The thirteen labels are 1, 2, 4, 7, 8, 11, 13, 15, 16, 17, "
                        + "32, 33, and 48. Their six bits are binary coordinates. The deleted labels "
                        + "are 1 and 15. Each deletion partitions into two independent six-element sets.")),
                    Paragraph(Text("The smaller class of a coherent coloring would have six elements "
                        + "and avoid both marks. Binary linear independence is equivalent to having nonzero "
                        + "XOR on every nonempty subset. Kernel reduction rules out all 462 candidates "
                        + "for the smaller class by checking it and both deletions of its complement."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("berczi-et-al-2026-simple-binary-singletons"),
                    ResolutionKind.Refuted)))));
}
