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
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The sum C(t) has frequencies 1, φ, φ² and φ³ with respective coefficients 1, 2, 2 and 1. Each term is the cosine of 2π times its frequency times the real time t."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("translation-error-torus-displacement"),
                DeclarationHandle.Create(Module + ".translationError_eq_torusDisplacement"),
                H("Exact torus formula for the uniform error"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each real τ, the supremum of |C(t+τ) − C(t)| over all real t equals the supremum of the torus displacement over both circle phases, using the phase shift (τ,φτ) modulo one.")),
                    Paragraph(Text(
                        "The identities φ² = 1+φ and φ³ = 1+2φ express the four characters on the phase torus. The real orbit t ↦ (t,φt) modulo one is dense by irrationality of φ, so the two suprema agree by continuity. The torus function attains its maximum 6 only at the origin, so the displacement vanishes only for the zero torus shift."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("inclusion-lengths-nonempty"),
                DeclarationHandle.Create(Module + ".inclusionLengths_nonempty"),
                H("Relative density of positive-tolerance almost periods"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At each ε > 0 there exists a positive length L such that every real closed interval [a,a+L] contains a real shift with uniform error at most ε. A finite torus subcover supplies a bound on the displacements needed to find such shifts."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("inclusion-length"), DeclarationHandle.Create(Module + ".inclusionLength"),
                H("Real closed-interval inclusion length"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The inclusion length is the infimum of the positive admissible lengths L. A shift belongs to the almost-period set when its uniform translation error is at most the tolerance."))),
                DescribeRole.Definition))));
}
