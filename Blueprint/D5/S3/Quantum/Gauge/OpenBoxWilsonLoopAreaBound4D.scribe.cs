using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Gauge;

internal sealed class OpenBoxWilsonLoopAreaBound4DDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.";
    private static LibraryNoteRef Ising => LibraryNoteRef.Create("D5/L/SpinModels/wegner2014generalizedising");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rectangular filling area and Wilson-loop bounds in the two-element gauge theory on an open four-dimensional box.",
        H("Wilson-loop bounds on four-dimensional open boxes"),
        Blocks(
            Paragraph(Text(
                "The incidence matrix gives the four geometric boundary links of each plaquette over "
                + "Z/2Z. A filling has mod-two boundary equal to the sum of the four rectangular side "
                + "chains. When a side length is zero, the coincident sides cancel.")),
            Describe.Lean(DescribeId.Create("hypercubic-filling-area"),
                DeclarationHandle.Create(Prefix + "hypercubic_4d_minimal_surface_area_bound"),
                H("Area of a four-dimensional plaquette filling"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every filling of an R by T axis-aligned rectangle has at least R T plaquettes. "
                    + "Pairing the boundary with an in-plane link ray forces odd parity in each "
                    + "projected footprint cell. The corresponding fibers are disjoint, so each "
                    + "contributes at least one distinct plaquette. The rectangle filling attains "
                    + "the bound, including when R T is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strong-coupling-4d"),
                DeclarationHandle.Create(Prefix + "strong_coupling_4d_minimal_surface_expansion_bound"),
                H("Four-dimensional strong-coupling bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Ising),
                Blocks(
                    Paragraph(Text(
                        "The normalized Wilson expectation divides the parity-inserted Boltzmann sum "
                        + "by the Boltzmann partition function. For every real β the parity expansion "
                        + "expresses this ratio as the prescribed-boundary surface sum divided by the "
                        + "closed-surface sum. Wegner's expansion supplies the closed-surface formula.")),
                    Paragraph(Text(
                        "For every real β ≥ 0 the expectation is nonnegative and at most the sum "
                        + "of tanh(β)^|M| over all inclusion-minimal fillings M in the box. Every "
                        + "exponent |M| is at least R T. Choose a minimal subfilling of each filling "
                        + "and subtract it to obtain a disjoint closed complement. Addition recovers "
                        + "the original filling, and the weights multiply. Summing over all such "
                        + "pairs bounds the numerator by the product of the minimal and closed "
                        + "sums. The closed sum includes the empty surface and cancels from the bound."))),
                DescribeRole.Theorem))));
}
