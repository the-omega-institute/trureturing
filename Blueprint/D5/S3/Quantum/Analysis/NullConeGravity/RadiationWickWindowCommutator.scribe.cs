using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class RadiationWickWindowCommutatorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The vacuum-to-pair entry detects a difference in radiation Wick coefficients, and the torus supplies distinct sampling frequencies.",
        H("Radiation Wick window commutator and lattice samples"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("radiation-wick-window-commutator"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/RadiationWickWindowCommutator.radiation_wick_window_commutator"),
                H("The finite pair entry and the lattice sample family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In the ordered basis of the vacuum and the opposite-momentum pair, use a two-by-two block with diagonal entries zero and twice the real number coefficient. Its lower-left entry is the complex pair coefficient and its upper-right entry is its conjugate. The lower-left commutator entry is twice the first number coefficient times the second pair coefficient minus twice the second number coefficient times the first pair coefficient.")),
                    Paragraph(Text("The squared length of the vector (n, m, 0) is injective in the natural numbers n and m with m positive and m squared at most n. For each natural L, the samples n = L squared plus i and m = j plus one use i below L squared and j below L. The image has L cubed elements and each sample is strictly below the square of twice L squared.")),
                    Paragraph(Text("The finite statements supply the commutator entry and sample count for the exact isotropic radiation model. The operator domains and Fourier uniqueness belong to the continuum argument."))),
                DescribeRole.Theorem)
        ), []));
}
