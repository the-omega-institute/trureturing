using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class SourceCoefficientDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed raising product is indexed by pairs i<j with j+λᵢ≤i+k in zero-based coordinates. Selecting a pair raises row i and lowers row j. Each signed term evaluates the shifted rows by reciprocal factorial, with zero at negative indices.", H("SourceCoefficient"), Blocks(
            Paragraph(Text("The signed raising product is indexed by pairs i<j with j+λᵢ≤i+k in zero-based coordinates. Selecting a pair raises row i and lowers row j. Each signed term evaluates the shifted rows by reciprocal factorial, with zero at negative indices.")),
            Describe.Lean(DescribeId.Create("sourcecoefficient-rows"),
                DeclarationHandle.Create(Module + ".rows"), H("rows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sourcecoefficient-raisingpairs"),
                DeclarationHandle.Create(Module + ".raisingPairs"), H("raisingPairs"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sourcecoefficient-reciprocalfactorial"),
                DeclarationHandle.Create(Module + ".reciprocalFactorial"), H("reciprocalFactorial"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sourcecoefficient-sourcecoefficient"),
                DeclarationHandle.Create(Module + ".sourceCoefficient"), H("sourceCoefficient"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sourcecoefficient-rows-rectangle"),
                DeclarationHandle.Create(Module + ".rows_rectangle"), H("rows_rectangle"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sourcecoefficient-rectangle-raising-sum-eq-det"),
                DeclarationHandle.Create(Module + ".rectangle_raising_sum_eq_det"), H("rectangle_raising_sum_eq_det"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sourcecoefficient-sourcecoefficient-rectangle-pos"),
                DeclarationHandle.Create(Module + ".sourceCoefficient_rectangle_pos"), H("sourceCoefficient_rectangle_pos"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
