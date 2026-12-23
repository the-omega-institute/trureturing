using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Moonshine;

internal sealed class QuaternionFourierWitnessDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A correlated Fourier space in the Moonshine cube",
        H("A correlated Fourier space in the Moonshine cube"),
        Blocks(
            Paragraph(Text("Work over a characteristic-two field with a root ω of ω² + ω + 1. " +
                "In the deleted module of five-coordinate words, let a, b, c, and d be the " +
                "four vectors with supports {1,2}, {1,3}, {3,4}, and {3,5}. The correlated " +
                "space is the image of the three-coordinate Fourier synthesis with mode " +
                "spaces ⟨b⟩, ⟨a,c⟩, and ⟨a,d⟩.")),
            Describe.Lean(
                DescribeId.Create("moonshine-fourier-deleted-space"),
                DeclarationHandle.Create(Module + ".space_deleted"),
                H("The deleted cube"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All three coordinates of a vector in the image have " +
                    "entry sum zero, since each of the four generating words does."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-fourier-rank-five"),
                DeclarationHandle.Create(Module + ".space_finrank"),
                H("Five independent parameters"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The parameters are recovered from the input by the inverse " +
                    "three-mode Fourier combinations, followed by selecting entries of the " +
                    "resulting words. This proves injectivity and dimension five."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-fourier-full-projections"),
                DeclarationHandle.Create(Module + ".space_projects"),
                H("Full coordinate projections"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every deleted word occurs in each of the three coordinates. " +
                    "An explicit inverse for the first coordinate uses its four independent entries. " +
                    "Rotating the cube transfers it to the other two coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-fourier-rotation"),
                DeclarationHandle.Create(Module + ".rotate_mem"),
                H("Cyclic rotation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cyclic rotation multiplies the two nonconstant Fourier " +
                    "modes by their eigenvalues, preserving their respective mode spaces."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-fourier-even-transpositions"),
                DeclarationHandle.Create(Module + ".evenTranspositions_mem"),
                H("Even pairs of transpositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Transposing the first two entries changes a word by a scalar " +
                    "multiple of a. That scalar is common across the three projections. Applying the " +
                    "transposition in an even number of coordinates cancels the constant Fourier " +
                    "component of the change. The two remaining mode spaces contain a."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-fourier-hermitian-isotropy"),
                DeclarationHandle.Create(Module + ".space_totally_isotropic"),
                H("Hermitian isotropy"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the field involution sends ω to ω², the sum of the " +
                    "three Hermitian dot products vanishes on every pair of vectors in the space. " +
                    "The mixed mode pairings vanish under the three Fourier phases. Each individual " +
                    "mode is totally isotropic, by the supports of its generating words."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-fourier-quaternion-vectors"),
                DeclarationHandle.Create(Module + ".witness_mem"),
                H("Two vectors for the group application"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit vector u and its scalar multiple ωu are in " +
                    "the space. For u use the mode coefficients 1, ω, ω, ω², and ω²."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-fourier-quaternion-incidences"),
                DeclarationHandle.Create(Module + ".witness_incidences"),
                H("Supports of nonzero binary combinations"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each of 1, ω, and 1+ω, the corresponding multiple of u " +
                    "has three nonzero entries in its first two coordinates and four equal nonzero " +
                    "entries in its third. These are the support incidences used by the Monster " +
                    "class lifts in the quaternion calculation."))),
                DescribeRole.Theorem),
            Paragraph(Text("The group lift and the restriction in degree-four cohomology are " +
                "separate formalization targets in trureturing-requests #1392.")))));
}
