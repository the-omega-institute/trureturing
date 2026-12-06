using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.StratifiedTightFrames;

internal sealed class StratifiedTightFramesOrbitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Permutation averages of squared Gram entries and centered moments.",
        H("Stratified Tight Frames Orbit"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesorbit-orbit-sum-sqgram"),
                DeclarationHandle.Create(Prefix + "orbit_sum_sqGram"),
                H("orbit_sum_sqGram"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a distinct pair, averaging squared Gram entries over all label permutations gives the Welch value."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesorbit-labels"),
                DeclarationHandle.Create(Prefix + "Labels"),
                H("Labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("One increasing ordered representative for each unordered pair."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesorbit-moment"),
                DeclarationHandle.Create(Prefix + "moment"),
                H("moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The squared Gram entry minus the Welch value for an increasing pair."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesorbit-continuous-moment"),
                DeclarationHandle.Create(Prefix + "continuous_moment"),
                H("continuous_moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The centered moment coordinates depend continuously on the synthesis matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesorbit-permute"),
                DeclarationHandle.Create(Prefix + "permute"),
                H("permute"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Relabeling the columns of a matrix UNTF produces a matrix UNTF."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesorbit-permute-one"),
                DeclarationHandle.Create(Prefix + "permute_one"),
                H("permute_one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The identity permutation leaves the frame fixed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesorbit-momentvector"),
                DeclarationHandle.Create(Prefix + "momentVector"),
                H("momentVector"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The vector of centered moments indexed by increasing label pairs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesorbit-continuous-momentvector"),
                DeclarationHandle.Create(Prefix + "continuous_momentVector"),
                H("continuous_momentVector"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Euclidean moment map is continuous."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesorbit-sum-momentvector-orbit"),
                DeclarationHandle.Create(Prefix + "sum_momentVector_orbit"),
                H("sum_momentVector_orbit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The moment vectors over the full relabeling orbit sum to zero, counting multiplicity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesorbit-issuntf-of-sum-momentvector-eq-zero"),
                DeclarationHandle.Create(Prefix + "isSUNTF_of_sum_momentVector_eq_zero"),
                H("isSUNTF_of_sum_momentVector_eq_zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A positive tuple of UNTFs with zero total moment has the prescribed stratification."))),
                DescribeRole.Theorem))));
}
