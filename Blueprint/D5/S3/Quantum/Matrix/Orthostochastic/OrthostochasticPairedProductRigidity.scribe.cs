using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Orthostochastic;
internal sealed class OrthostochasticPairedProductRigidityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "OrthostochasticPairedProductRigidity", H("Exact complementary product and sign-order rigidity"), Blocks(
            Describe.Lean(DescribeId.Create("complementary-equal-products-force-cross-pair"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticPairedProductRigidity.complementary_equal_products_force_cross_pair"),
                H("Equal complementary products force a cross-pairing"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an actual positive four-term product vector, a normalized signed zero sum whose two complementary pair parities agree, together with equality of the two pair products, forces exact cross-pair equality. This supplies the algebraic rigidity used in adjacent-defect and degree-one complementary-matching exclusions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("balanced-two-pairs-strict-extremes"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticPairedProductRigidity.balanced_two_pairs_strict_extremes"),
                H("Strict extremes of a two-plus-two balance"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equal pair sums with no indicated opposite-side equality give exactly four strict cross-side order alternatives. In each alternative the extreme magnitudes lie on the same side of the cut. No strict ordering of same-side magnitudes is imposed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singleton-balance-strictly-largest"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticPairedProductRigidity.singleton_balance_strictly_largest"),
                H("Dominance of the singleton in a positive balance"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A singleton magnitude balancing the sum of three strictly positive magnitudes is strictly larger than each of the other magnitudes. This is the actual positive order condition used in local one-plus-three witness charts."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-signed-defects-force-equal-products"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticPairedProductRigidity.two_signed_defects_force_equal_products"),
                H("Two equal absolute signed defects have equal positive products"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For two independently witnessed nonzero wedge defects, equality or opposite equality of their signed values forces the underlying actual positive rectangle products to agree. The proof derives the absolute defect formula from the two local real signs, rather than taking it as an assumption."))), DescribeRole.Theorem)
        )));
}
