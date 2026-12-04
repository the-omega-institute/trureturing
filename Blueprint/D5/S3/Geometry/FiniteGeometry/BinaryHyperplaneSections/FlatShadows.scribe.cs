using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections;

internal sealed class BinarySectionFlatShadowsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FlatShadows.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/kurz2026alphapoints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exterior shadows in the focal quotient.",
        H("Exterior shadows in the focal quotient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("flatshadows-exists-focal-quotient"), DeclarationHandle.Create(Prefix + "exists_focal_quotient"),
                H("Exists focal quotient"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Quotienting a beta-flat by its focal radical gives a four-dimensional space with a nondegenerate alternating form that pulls back to the form on the flat."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flatshadows-quotient-eq-iff"), DeclarationHandle.Create(Prefix + "quotient_eq_iff"),
                H("Quotient eq iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two points of the flat have the same quotient image exactly when they are equal or differ by the radical point."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flatshadows-shadow-bound-of-isotropic-covers-meet"), DeclarationHandle.Create(Prefix + "shadow_bound_of_isotropic_covers_meet"),
                H("Shadow bound of isotropic covers meet"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The exterior shadow misses at least two radical pairs under the given quotient and trace conditions. The five projected traces cannot form a spread disjoint from the inner spread or miss just one quotient point."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flatshadows-isotropic-covers-meet-four"), DeclarationHandle.Create(Prefix + "isotropic_covers_meet_four"),
                H("Isotropic covers meet four"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two covers of a nondegenerate alternating binary four-space by at most five isotropic lines each must share a line. Equality in the point count makes each cover a spread."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("flatshadows-no-equality-in-beta-flat"), DeclarationHandle.Create(Prefix + "no_equality_in_beta_flat"),
                H("No equality in beta flat"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A six-dimensional section with all foci in a beta-flat cannot have exactly 41 nonfocal points."))),
                DescribeRole.Theorem))));
}
