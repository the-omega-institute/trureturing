using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Nijenhuis;

internal sealed class ConservationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Nijenhuis/Conservation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/bolsinovkonyaevmatveev2026nijenhuis");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The companion flow conserves the paper's two integrals and satisfies a lower-root identity throughout its real invertible domain.",
        H("Conservation in the original companion coordinates"),
        Blocks(
            Node("quintic", "quintic", "Potential in coefficient coordinates", DescribeRole.Definition,
                "For real a₀ through a₅, quintic is the polynomial with these coefficients in increasing degree from zero through five. The leading coefficient is allowed to vanish."),
            Node("levels", "levels_of_hamiltonian_equation", "Both levels follow from the Hamiltonian equation", DescribeRole.Theorem,
                "Choose any real coefficients a₀ through a₅ and let c be their polynomial. Let I be an open preconnected set of real times, σ a real number, and η a phase curve. At every t in I assume z ≠ 0 and that η has derivative σ times the original H-Hamiltonian field at η(t). For every s in I and every t in I, H(η(t)) = H(η(s)) and F(η(t)) = F(η(s)). The discriminant is unrestricted.",
                "For η = ((w,z),(L,R)), the Hamiltonians are H = LR + wR²/2 + g₁ and F = (−L²−2wLR+(z−w²)R²)/2−g₂. Reduction of c(M)M⁻¹ to g₁M+g₂Id gives ∂wg₂ = −z ∂zg₁ and ∂zg₂ = ∂wg₁ + w ∂zg₁. These identities make the derivatives of H and F vanish along the original Hamiltonian field."),
            Node("lower-root-level", "lower_root_level", "Lower separation identity on the closed real domain", DescribeRole.Theorem,
                "For any real a₀ through a₅ and any phase point with w²−4z ≥ 0 and z ≠ 0, let c be the associated polynomial, x and y the upper and lower roots of s²+ws+z, and r = −L+xR. Then −yr² = 2(c(y)+F y−H y²) at that phase point. The identity includes the case x = y."))));

    private static DocumentBlock Node(string id, string name, string heading, DescribeRole role,
        params string[] prose) =>
        Describe.Lean(DescribeId.Create("nijenhuis-conservation-" + id),
            DeclarationHandle.Create(Module + "." + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks([.. prose.Select(line => Paragraph(Text(line)))]), role);
}
