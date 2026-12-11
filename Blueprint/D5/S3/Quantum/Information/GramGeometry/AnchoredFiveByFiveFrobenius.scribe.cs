using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class AnchoredFiveByFiveFrobeniusDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attained Frobenius distance from an anchored five-by-five Gram to the sharp purity orbit.",
        H("Frobenius distance at eigenvalue five"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-five-by-five-raw-distance"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_maximizer_distance"),
                H("Exact raw distance to a sharp purity maximizer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a finite-output real coefficient factor G with five-dimensional inputs. " +
                        "Assume that G preserves the product of squared norms on all real product vectors " +
                        "and that its Gram R has a unit eigenvector of eigenvalue five. Let L be the sum " +
                        "of the five largest eigenvalues of R counted with multiplicity. Over the normalized " +
                        "real flat purity maximizers B, the squared Frobenius distance from R to 25B " +
                        "attains its minimum at (2/3)(19 − L)².")),
                    Paragraph(Text(
                        "The characteristic polynomial gives the ordered spectrum and the lower bound " +
                        "follows from the trace inequality. In aligned product coordinates the Gram and a " +
                        "sharp reference share a common matrix term. A proper rotation arranges their " +
                        "alternating four-forms on the same ray when the input form is nonzero. The " +
                        "common term cancels, giving an attaining matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("anchored-five-by-five-normalized-distance"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_normalized_maximizer_distance"),
                H("Exact normalized distance to the maximizing class"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With the same hypotheses, the squared Frobenius distance from R/25 to the " +
                    "normalized flat purity maximizing class attains its minimum at 2(19 − L)²/1875."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("anchored-five-by-five-normalized-orbit-distance"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius.anchored_normalized_productOrbit_distance"),
                H("Exact normalized distance to the product rotation orbit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix any normalized real flat purity maximizer C. Its orbit under independent " +
                    "determinant-one orthogonal changes of the two five-dimensional factors is the " +
                    "maximizing class. The squared Frobenius distance from R/25 to that orbit attains " +
                    "its minimum at 2(19 − L)²/1875."))),
                DescribeRole.Theorem))));
}
