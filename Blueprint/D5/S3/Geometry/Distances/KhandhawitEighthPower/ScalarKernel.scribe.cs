using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Distances.KhandhawitEighthPower;

internal sealed class ScalarKernelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/khandhawit2026constant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The monic zonal functions H1–H4 and radial weights f1–f4 are shared by harmonic extraction and pairing. The normalized angular polynomial is a square. The correction is strictly positive for distinct positive radii and cosines between minus one and one, including reciprocal radii.",
        H("Eighth-power scalar kernel"),
        Blocks(
            Paragraph(Text("The source problem is Khandhawit Conjecture 4.3 at p = 4.")),
            Describe.Lean(
                DescribeId.Create("khandhawit-distance-expansion"),
                DeclarationHandle.Create(Prefix + "distance_expansion"),
                H("distance expansion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Sections 1.1–1.2 supply the monic basis and general expansion. The explicit degree-four coefficients give the repository specialization for every positive real dimension parameter and arbitrary real arguments."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-angular-expansion"),
                DeclarationHandle.Create(Prefix + "angular_expansion"),
                H("angular expansion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The angular square has constant coefficient one and four zonal coefficients b1 through b4."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-angular-diagonal"),
                DeclarationHandle.Create(Prefix + "angular_diagonal"),
                H("angular diagonal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At cosine one the kernel equals d(d+3)/2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-angular-nonneg"),
                DeclarationHandle.Create(Prefix + "angular_nonneg"),
                H("angular nonneg"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For d at least two the angular kernel is nonnegative on the whole real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-tau-ge-one"),
                DeclarationHandle.Create(Prefix + "tau_ge_one"),
                H("tau ge one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive radius the symmetrized radius is at least one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-unequal-radius-correction-pos"),
                DeclarationHandle.Create(Prefix + "unequal_radius_correction_pos"),
                H("unequal radius correction pos"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The correction in equation (5) equals twice the sum of the radial gap and the three weighted harmonic gaps. The gap comparisons and scalar discriminant estimate give strict positivity when the symmetrized radii differ. When the symmetrized radii agree but the original radii differ, the harmonic gaps vanish and the radial gap is strictly positive. Both arguments cover positive radii, d at least two, and cosines in [-1, 1]. For distinct positive radii, dividing the correction by the positive radial average minus one gives the normalized expression in equation (6)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-w4-normalization"),
                DeclarationHandle.Create(Prefix + "W4_normalization"),
                H("W4 normalization"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The symmetrized weighted row kernel equals twice the fourth power of the radius product times the angular square plus correction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-w4-pos-of-ne"),
                DeclarationHandle.Create(Prefix + "W4_pos_of_ne"),
                H("W4 pos of ne"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each unequal-radius pair contributes strictly positively by W4_normalization, angular_nonneg and unequal_radius_correction_pos. The positive radial prefactor multiplies the sum of a nonnegative angular kernel and a strictly positive correction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-w4-self"),
                DeclarationHandle.Create(Prefix + "W4_self"),
                H("W4 self"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For equal positive radii the paired kernel reduces to twice the eighth power of the radius times the angular kernel."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-w4-nonneg"),
                DeclarationHandle.Create(Prefix + "W4_nonneg"),
                H("W4 nonneg"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every pair of positive radii with a valid cosine contributes nonnegatively."))),
                DescribeRole.Theorem)),
        []));
}
