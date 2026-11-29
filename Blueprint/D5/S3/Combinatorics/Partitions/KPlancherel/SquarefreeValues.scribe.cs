using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class SquarefreeValuesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/SquarefreeValues";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A squarefree exponent splits over disjoint sets in a product. Grouping factors by size gives the multinomial coefficient and hence multiplicativity after factorial normalization.", H("SquarefreeValues"), Blocks(
            Paragraph(Text("A squarefree exponent splits over disjoint sets in a product. Grouping factors by size gives the multinomial coefficient and hence multiplicativity after factorial normalization.")),
            Describe.Lean(DescribeId.Create("squarefreevalues-squarefree"),
                DeclarationHandle.Create(Module + ".squarefree"), H("squarefree"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("squarefreevalues-hasvalue"),
                DeclarationHandle.Create(Module + ".HasValue"), H("HasValue"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("squarefreevalues-one"),
                DeclarationHandle.Create(Module + ".one"), H("one"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("squarefreevalues-mul"),
                DeclarationHandle.Create(Module + ".mul"), H("mul"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("squarefreevalues-prod"),
                DeclarationHandle.Create(Module + ".prod"), H("prod"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("squarefreevalues-hasvalue-hsymm"),
                DeclarationHandle.Create(Module + ".hasValue_hsymm"), H("hasValue_hsymm"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
