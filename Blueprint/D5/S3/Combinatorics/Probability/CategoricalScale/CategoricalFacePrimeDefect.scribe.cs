using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalFacePrimeDefectDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFacePrimeDefect", H("Actual prime-reduced face defect and literal minor obstruction"), Blocks(
            Describe.Lean(DescribeId.Create("face-mod-rank"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.faceModRank"),
                H("Actual prime-reduced free image rank"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reduce the literal free-column matrix, determined by the original closed-box fibre, into the prime field and take the dimension of its image."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("actual-face-prime-forced-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_prime_forced_bound"),
                H("Prime rank forces enough endpoint coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an onto integral row map, the literal actual forced count plus prime-reduced free rank is at least the original row rank. The integral target surjectivity descends to the prime field, and the split column images span it."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-face-mod-rank-le-integral"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_mod_rank_le_integral"),
                H("Reduction cannot increase free image rank"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected actual free-image integer factorization through its integral basis bounds the rank after reduction by the integral free-image rank."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-face-prime-excess"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_prime_excess"),
                H("Prime rank loss is bounded by actual forced excess"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every prime, the difference between actual integral free-image rank and prime-reduced rank is at most the actual forced count minus free-span codimension, in natural-number arithmetic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-prime-unit-minor-forced-count"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_unit_minor_forced_count"),
                H("Every prime-unit full panel uses sufficiently many forced columns"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A literal full panel whose determinant is not divisible by the given prime must contain enough forced coordinate occurrences to span the missing modular free-image directions. The selected free columns factor through the actual original free image."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-prime-unit-minor-exists"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_unit_minor_exists"),
                H("Each prime has an original prime-unit full panel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each prescribed prime, the onto integral original matrix has a selected square panel of literal original columns whose determinant is not divisible by that prime. The proof extends the empty independent family to a basis of the prime-reduced actual column span."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-prime-small-forced-minor-dvd"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_small_forced_minor_dvd"),
                H("Too few forced columns implies prime divisibility"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every original full panel with too few actual forced-column occurrences has determinant divisible by the given prime. This is the native prime-rank obstruction; the Smith invariant-factor interpretation and sharp connected categorical torsion-group construction remain written mathematics."))), DescribeRole.Theorem)
        )));
}
