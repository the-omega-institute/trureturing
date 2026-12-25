using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class ReflectionCyclicJetNormDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual cube-zero cyclic reflection jet norm",
        H("Actual cube-zero cyclic reflection jet norm"), Blocks(
            Describe.Lean(DescribeId.Create("reflection-cyclic-jet-prod-readout"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.jet_prod_readout"),
                H("Finite multiplicative jets keep the residue product and add both log coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact old normalized two-jet product identity is a live private helper; the finite product theorem computes all three coordinates simultaneously by induction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-cyclic-norm-coordinates"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.cyclic_norm_coordinates"),
                H("The full arithmetic p-cycle has no principal coordinate through degree two"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The equal-residue product collapse from the original reflection norm calculation is consumed together with the normalized finite product theorem and the cancellation of the full arithmetic index sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-cyclic-norm-actual"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.cyclic_norm_actual"),
                H("The full jet product equals the constant in an actual cube-zero algebra"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A multiplicative evaluation into the literal commutative algebra with a cube-zero element transports the finite product identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-actual-rotation-iterate"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.actual_rotation_iterate"),
                H("A ring action with first ramified correction realizes the arithmetic jet orbit"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fixing the coefficient algebra and mapping the nilpotent parameter e to e plus C(c)e squared gives the explicit kth orbit by induction, rather than assuming the sequence of conjugate coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-actual-rotation-norm"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.actual_rotation_norm"),
                H("The norm of the actual cyclic ring action collapses to the constant residue"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The true iterated ring action, nilpotent algebra realization, and finite product calculation give the complete p-fold norm. The field attachment must supply the cube-zero model and ring action; no WSS prime or global settlement is asserted."))), DescribeRole.Theorem))));
}
