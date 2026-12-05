using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Fourier.GoldenInclusion;

internal sealed class CosineTranslationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Fourier/GoldenInclusion/CosineTranslation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/przybylski2026golden");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The real uniform translation error of the scale-one golden cosine sum is a supremum on the phase torus.",
        H("Translation error and inclusion length of the golden cosine sum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cosine-sum"), DeclarationHandle.Create(Module + ".cosineSum"),
                H("The scale-one golden cosine sum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Proposition 6.2 gives the four-frequency expansion at any positive scale u. At u = 1, the frequencies are 1, φ, φ² and φ³ with respective coefficients 1, 2, 2 and 1. Each term is the cosine of 2π times its frequency times the real time t."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("translation-error-torus-displacement"),
                DeclarationHandle.Create(Module + ".translationError_eq_torusDisplacement"),
                H("Exact torus formula for the uniform error"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For each real τ, the supremum of |C(t+τ) − C(t)| over all real t equals the supremum of the torus displacement over both circle phases, using the phase shift (τ,φτ) modulo one.")),
                    Paragraph(Text(
                        "Lemma 6.6 proves density of the line t ↦ (ut,φut) modulo one for every u > 0. Remark 6.7 gives both the four-character sum and the product of cosine squares on the torus, together with C(t) = Γ(ut,φut). Proposition 6.8 uses the dense line to take the displacement supremum for the Fibonacci shifts Fₙ/u. Applying continuity to the translated difference at an arbitrary real shift gives the all-shift identity at u = 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("inclusion-lengths-nonempty"),
                DeclarationHandle.Create(Module + ".inclusionLengths_nonempty"),
                H("Relative density of positive-tolerance almost periods"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Lemma 6.3 gives relative density for trigonometric polynomials, which applies to the sum in Proposition 6.2 with the weak error bound of Definition 2.9. In the torus proof a finite subcover gives one positive length L such that every real closed interval [a,a+L] contains a shift with uniform error at most ε."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("inclusion-length"), DeclarationHandle.Create(Module + ".inclusionLength"),
                H("Real closed-interval inclusion length"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The definition preceding Proposition 6.11 takes the infimum of the positive admissible lengths L for ε > 0. Definition 2.9 puts a shift in the almost-period set when its uniform translation error is at most the tolerance."))),
                DescribeRole.Definition))));
}
