using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class AlgebraicCommutantsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/AlgebraicCommutants.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Algebra of the meridian commutant and a basis of the global commutant",
        H("The single-meridian algebra and the global orbit sums"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cone-address-single-algebra"),
                DeclarationHandle.Create(Module + "cone_commutant_alg_equiv"),
                H("The single-meridian commutant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rational operators commuting with one meridian are isomorphic as a rational algebra to a product of two four-by-four rational matrix algebras. Addition and multiplication in the product are componentwise. The meridian flips the first corner bit in both copies. A commuting matrix has equal diagonal blocks and equal off-diagonal blocks. Their sum and difference are its matrices on the two sign spaces. Taking half the sum and half the difference recovers the original blocks."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cone-address-global-orbit-basis"),
                DeclarationHandle.Create(Module + "global_orbit_sum_basis"),
                H("The eight orbit sums and their multiplication"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full simultaneous corner-permutation commutant has a rational basis indexed by an ordered pair of copy labels and the choice of equal or distinct corners. For each pair, the basis matrices are the corresponding copy matrix unit tensored with the identity I or the distinct-corner matrix K. The corner identity is K squared equals 3I plus 2K. Two changes of corner have three intermediate corners when they return to their starting corner and two when they reach a different corner."))),
                DescribeRole.Theorem))));
}
