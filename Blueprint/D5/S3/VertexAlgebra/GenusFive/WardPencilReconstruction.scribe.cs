using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.GenusFive;

internal sealed class WardPencilReconstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bounded Ward pencil reconstruction",
        H("Bounded Ward pencil reconstruction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bounded-pencil-reconstruction"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/GenusFive/WardPencilReconstruction.bounded_pencil_reconstruction"),
                H("Two monic congruences and one point value"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Over a field, let M and N be coprime monic polynomials and let R and S "
                        + "represent residues modulo M and N respectively. Choose U and V with UM + VN = 1. "
                        + "The remainder Q₀ of UMS + VNR modulo MN has both residues and degree strictly below deg(MN).")),
                    Paragraph(Text("At a point a with M(a) and N(a) nonzero, the unique polynomial of degree "
                        + "at most deg(MN) with those residues and value v is Q₀ plus MN times the constant "
                        + "(v − Q₀(a))/(M(a)N(a)). The difference of two candidates is divisible by MN. "
                        + "The degree bound makes the quotient constant and its value at a forces it to vanish. "
                        + "Monic constant moduli are allowed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ward-pencil-reconstruction"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/GenusFive/WardPencilReconstruction.ward_pencil_reconstruction"),
                H("Residual jets, central Taylor terms and a smooth pivot"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let D be monic and coprime to its derivative. Prescribe three residues modulo D "
                        + "for the value, derivative and second Hasse derivative, and one residue modulo Xᵏ "
                        + "for the central Taylor terms. Assume k = 0 or D(0) is nonzero.")),
                    Paragraph(Text("Start with the order-zero residue. Add a multiple of D using the inverse of D′ "
                        + "modulo D to correct the derivative residue. Then add a multiple of D² using the "
                        + "square of that inverse to correct the second Hasse derivative residue. The three "
                        + "residues specify one congruence modulo D³.")),
                    Paragraph(Text("Combining the cubic congruence with the central residue gives a representative Q₀ "
                        + "of degree strictly below deg(D³Xᵏ). For every a with D(a) and aᵏ nonzero and every "
                        + "prescribed value v, the unique solution of degree at most deg(D³Xᵏ) is Q₀ plus "
                        + "D³Xᵏ times the constant (v − Q₀(a))/(D(a)³aᵏ). In the genus-five cube and Wagner "
                        + "comparison, D is the residual simple-node discriminant and a is the smooth comparison point."))),
                DescribeRole.Theorem))));
}
