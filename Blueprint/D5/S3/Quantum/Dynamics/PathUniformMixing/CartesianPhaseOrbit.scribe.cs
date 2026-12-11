using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class CartesianPhaseOrbitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The joint positive-time closure is the product of the positive-mode torus and the folded phase torus.",
        H("The common positive-time phase closure"),
        Blocks(
            Describe.Lean(DescribeId.Create("closure-positive-joint-phase-orbit"),
                DeclarationHandle.Create(Prefix + "closure_positive_joint_phaseOrbit"),
                H("Product of the marginal closures"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a be a natural number and p an odd prime. Use the positive eigenvalues for the path of modulus 2^a and the signed even-mode eigenvalues for the path of modulus p². Follow both phase vectors at the same strictly positive real time.")),
                    Paragraph(Ref("D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.mixed_integer_relation_iff"), Text(" splits the relations between the frequency lists. Each integer character trivial along the joint orbit is therefore trivial separately on the two marginal closures. The character description of a real phase orbit identifies the joint closure with their product. The left factor is a full torus and the right factor has product one in each nonzero folded residue block.")),
                    Paragraph(Text("At p = 3 the relation between one-based adjacency modes θ₁ = θ₂ + θ₄ gives the signed relation β₁ + β₂ + β₄ = 0. The folded block is {1, 2, 4} in signed even-mode indices, while label 3 has folded residue zero. [Viren, §7](https://arxiv.org/html/2612.12347v1#S7)"))),
                DescribeRole.Theorem))));
}
