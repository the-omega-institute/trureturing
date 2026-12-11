using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class BargmannSquareClassIsolationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Square-class obstruction for physical Born triangles",
        H("Square-class obstruction for physical Born triangles"), Blocks(
            Describe.Lean(DescribeId.Create("mub-bargmann-single-heron-flip"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannSquareClassIsolation.singleFlipImpossible"),
                H("One edge cannot independently reverse its Heron square root"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full complex Bargmann transport, not only its real part, has a nonzero change when exactly one nondegenerate edge reverses orientation. A multiquadratic sign automorphism fixing all three sector determinant roots must therefore flip zero, two, or three edge roots. The field automorphism and physical spinor assembly are written deductions; the displayed cancellation is the Lean theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-bargmann-even-flips-force-pure"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannSquareClassIsolation.evenFlipsForcePure"),
                H("The three even flips would force all real coordinates to vanish"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The oriented Heron imaginary part is shared by the three cyclic overlap pairs. Their real parts sum to minus one half of the sum of three strictly positive pair products; thus a dimension-two sector-fixed sign group is impossible on this chart. The paper consequence is square-class rank increase at most one over the determinant radicands."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-bargmann-cyclic-pair-equal-born"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannSquareClassIsolation.cyclicPairEqualBorn"),
                H("A two-edge sign flip requires identical normalized Born triples"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cyclic phase cancellations force proportional length squares; equal nonzero total Born weight promotes proportionality to equality of the three ordered sector probabilities. On a triangle with three distinct edge triples only an all-three flip can survive. This is a necessary constraint for nondegenerate common-C3 data, not an unrestricted dimension-six MUB result."))), DescribeRole.Theorem))));
}
