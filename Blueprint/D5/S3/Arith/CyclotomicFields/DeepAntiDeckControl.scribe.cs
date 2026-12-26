using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class DeepAntiDeckControlDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deep ordinary anti deck control", H("Actual deep norm and rotation-difference module control"), Blocks(
            Describe.Lean(DescribeId.Create("actual-deep-anti-deck"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/DeepAntiDeckControl.actual_deep_anti_deck"),
                H("Exact square-zero deck action and normalized norm-kernel quotient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For supplied actual relative norm and extension maps, assume the norm is onto, its kernel is the literal rotation-difference image killed by an odd modulus, modulus-torsion lies in the modulus multiples, and the extension of norm equals the protected literal cyclic trace. Then the deck deviation squares to zero, all iterates are exactly affine in their exponent, the literal odd trace equals multiplication by the modulus, the extension image is precisely the modulus-multiple lattice, and its kernel is the norm image of modulus-torsion. The same protected deck operator has exact power-difference images and descends to a surjective normalized quotient map onto the norm-kernel submodule, whose kernel is given by fixed representatives. The actual compatible tilted field hypotheses, arithmetic invariant-factor multiplicities, faithfulness and class-field identifications are written proofs, not native conclusions of this module interface."))), DescribeRole.Theorem))));
}
