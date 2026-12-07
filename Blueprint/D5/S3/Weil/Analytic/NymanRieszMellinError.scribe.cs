using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Analytic;

internal sealed class NymanRieszMellinErrorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The squared Mellin error of a Riesz cutoff",
        H("The squared Mellin error of a Riesz cutoff"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("riesz-mellin-error"),
                DeclarationHandle.Create(
                    "D5/S3/Weil/Analytic/NymanRieszMellinError.riesz_mellin_error"),
                H("Fixed damping gives an integrable squared error with cutoff decay"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Weil/baezduarte2002nyman")),
                Blocks(
                    Paragraph(Text(
                        "Suppose zeta has no zeros to the right of the critical line away "
                        + "from its pole. Fix damping e in (0, 1/4] and a shift b in (0, e). "
                        + "On the line 1/2 + e + it, subtract the reciprocal zeta value "
                        + "from the first-order Riesz-weighted Möbius sum up to X. Multiply "
                        + "this difference by ζ(s)/s at s = 1/2 − e + it. The squared norm "
                        + "is integrable over real t, and its integral is at most K X^(-2b) "
                        + "with one K > 0 for all real X ≥ 1.")),
                    Paragraph(Text(
                        "On the right line, the zeta growth bound at large heights extends "
                        + "across a compact segment that avoids the pole. Reflection and "
                        + "the lower bound for the left-line denominator give the global "
                        + "multiplier estimate. Using height exponent 1/16 in each of the "
                        + "right-line zeta bound and the Riesz cutoff bound gives a squared "
                        + "majorant proportional to (1 + |t|)^(-5/4), including e = 1/4.")),
                    Paragraph(Text(
                        "The constant can depend on e and b. The estimate is in Mellin "
                        + "variables. A norm bound for the finite dilation sums also needs "
                        + "their Mellin identity and the hypotheses of Mellin–Plancherel."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/Analytic/NymanDampedMobiusRiesz")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/Analytic/NymanZetaReflectionBound")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/ZetaPntBounds/MobiusBoundaryClusterExclusion"))
        ]));
}
