using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit.Axial;
internal sealed class KramersCrossMassCubeInvariantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "KramersCrossMassCubeInvariant", H("Character-free actual cross-mass cube obstruction"), Blocks(
            Describe.Lean(DescribeId.Create("actual-cross-mass-cube-invariant"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersCrossMassCubeInvariant.actual_cross_mass_cube_invariant"),
                H("Actual component mass equations force a character-free invariant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Four literal complex component arrays with complementary unit row norms and four unit relative phases give the actual first relative component through the protected firstRelative and first_component_factor interface. Its prescribed squared masses force three real affine equations in the shared phase. The imaginary part of their weighted cyclic adjacent-product sum vanishes. The four raw adjacent rows may differ from the actual component adjacent products by common unit phase corrections; the cube invariant cancels all such corrections exactly. Nonzero invariant therefore obstructs actual cross-mass compatibility, without support division or a coefficient-rank assumption. This is a necessary condition only, not the full unit-circle or cyclic unbiasedness test and not a quaternionic quartet no-go in general."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nonzero-mass-character-iff"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersCrossMassCubeInvariant.nonzero_mass_character_iff"),
                H("Nonzero weighted sum determines the unique determinant-compatible character"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonzero weighted adjacent sum Q and a unit product correction K with the specified positive normalization, the cube invariant vanishes exactly when a unit character eta with eta cubed equal to K makes the determinant expression Im(eta Q) vanish. In this case any such character is uniquely the rational expression K Q/conj Q, so no cube-root branch enumeration is required. The hypothesis Q nonzero is explicit. This is determinant compatibility only; existence of a compatible common unit-circle mass phase or further physical constraints is not inferred. The separately written exact shape-box counterexample uses this invariant with independently verified rational interval bounds."))), DescribeRole.Theorem)
        )));
}
