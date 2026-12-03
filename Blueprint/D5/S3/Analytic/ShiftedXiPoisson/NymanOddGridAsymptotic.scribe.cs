using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanOddGridAsymptoticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Large-order Nyman sampling thresholds",
        H("The interior threshold for odd Nyman grids"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("even-derivative-root"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanOddGridAsymptotic.kernel_even_unique_root"),
                H("Existence and uniqueness of the interior root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive even n, the n-th derivative of the Nyman interpolation kernel H has "
                    + "one zero in (0,1). The derivative is positive sufficiently near zero and negative "
                    + "sufficiently near one. Continuity supplies an interior zero, and the odd derivative "
                    + "sign gives strict decrease. For n = 2, put s = √(1−b). Direct differentiation gives "
                    + "H''(b) = (4s−1)/(2s³(1−s)⁴), hence the zero occurs at b = 15/16."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-square-root-branch"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanOddGridAsymptotic.tendsto_normalized_sqrt_branch_derivative"),
                H("Uniform normalization of the square-root branch"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write F(b) = (1 + √(1−b))⁻², so H(b) = 4/b² − 2/b − F(b) in the interior. "
                    + "For any depth sequence eventually in (0,1), n raised to 3/2 times (1−b) raised to n, "
                    + "multiplied by F^(n)(b)/(n! √(1−b)), tends to 1/√π. The integral formula for F follows "
                    + "by rational partial fractions. On a neighborhood of an interior depth the differentiated "
                    + "integrands are bounded by a fixed multiple of (1+u²)⁻¹. "
                    + "The change of variables u² = (1−b)x/(1−x) reduces the normalized integral to the "
                    + "interval (0,1). For n ≥ 2 and b and x in (0,1), the density lies between √x times "
                    + "(1−x) raised to n+1 and √x times (1−x) raised to n−2. Both bounds give the same "
                    + "Gamma limit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("odd-grid-threshold-asymptotic"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanOddGridAsymptotic.threshold_asymptotic"),
                H("The centered depth limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let bₙ be the interior zero for positive even order n. Then "
                        + "n(bₙ−1/2) − (5/8) log n tends to log(16√(2π))/4. "
                        + "At every fixed depth below 1/2 the pole term eventually dominates. Above 1/2 "
                        + "the square-root term eventually dominates. Strict decrease brackets bₙ and "
                        + "forces bₙ to tend to 1/2. At the zero, the ratio (bₙ/(1−bₙ)) raised to n "
                        + "and divided by n raised to 5/2 tends to 16√(2π). A quadratic remainder for the "
                        + "log-odds change of coordinates transfers this limit to the depth.")),
                    Paragraph(Text("The "),
                        Ref("D5/S3/Analytic/ShiftedXiPoisson/NymanOddLastDepth.singular_grid_ending_at_iff"),
                        Text(" characterizes singular grids at a prescribed interior last depth b. A grid with "
                            + "n+1 distinct positive nodes exists with zero leading coefficient exactly when "
                            + "b > bₙ, with all earlier depths free to vary. At b ≤ bₙ every such grid has "
                            + "positive coefficient."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanOddLastDepth"))
        ]));
}
