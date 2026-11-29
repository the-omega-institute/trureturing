using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Gauge;

internal sealed class OpenBoxWilsonLoopAreaBound4DDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.";
    private static LibraryNoteRef Ising => LibraryNoteRef.Create("D5/L/SpinModels/wegner2014generalizedising");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp rectangular filling area and Wilson-loop bounds in the two-element gauge theory on finite open boxes.",
        H("Wilson-loop bounds on finite-dimensional open boxes"),
        Blocks(
            Paragraph(Text(
                "The incidence matrix gives the four geometric boundary links of each plaquette over "
                + "Z/2Z. A filling has mod-two boundary equal to the sum of the four rectangular side "
                + "chains. The rectangle supplies two ordered coordinate axes and fit conditions so "
                + "its cells lie in the box. Transverse widths may be zero. The proof uses the open "
                + "box ray test for boundary parity and finite sums over binary chains.")),
            Paragraph(Text(
                "The open-box geometry and binary surface expansion come from the original "
                + "[Wilson-loop formalization and its contributors]"
                + "(https://github.com/the-omega-institute/trureturing/pull/34647).")),
            Describe.Lean(DescribeId.Create("hypercubic-filling-area"),
                DeclarationHandle.Create(Prefix + "rectangle_filling_minimum_area"),
                H("Minimum area of a rectangular plaquette filling"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Every filling with the prescribed boundary of an R by T axis-aligned "
                        + "rectangle has at least R T plaquettes. Pairing the boundary with an "
                        + "in-plane link ray forces odd parity in each projected footprint cell. "
                        + "The fibers are disjoint, so each contributes a distinct plaquette. The "
                        + "canonical filling has the prescribed boundary and exactly R T plaquettes.")),
                    Paragraph(Text(
                        "The boundary condition is necessary. For a unit rectangle the zero chain "
                        + "has zero boundary and empty support, so it would violate 1 ≤ 0 if it "
                        + "were counted as a filling. Directly counting the boundary links gives this example on the open box "
                        + "with widths (1, 1, 0, 0). When either side length is zero, coincident sides "
                        + "cancel and the canonical filling is the zero chain."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strong-coupling-4d"),
                DeclarationHandle.Create(Prefix + "strong_coupling_minimal_surface_expansion_bound"),
                H("Strong-coupling bound on the Wilson expectation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Ising),
                Blocks(
                    Paragraph(Text(
                        "The normalized Wilson expectation divides the parity-inserted Boltzmann sum "
                        + "by the Boltzmann partition function. For every real β the parity expansion "
                        + "expresses this ratio as the prescribed-boundary surface sum divided by the "
                        + "closed-surface sum. Wegner's expansion supplies the closed-surface formula.")),
                    Paragraph(Text(
                        "For every real β ≥ 0 the expectation is nonnegative and at most the sum "
                        + "of tanh(β)^|M| over all inclusion-minimal fillings M in the box. Choose "
                        + "a minimal subfilling of each filling "
                        + "and subtract it to obtain a disjoint closed complement. Addition recovers "
                        + "the original filling, and the weights multiply. Summing over all such "
                        + "pairs bounds the numerator by the product of the minimal and closed "
                        + "sums. The closed sum includes the empty surface and is at least one for "
                        + "nonnegative coupling. Every exponent |M| is at least R T independently "
                        + "of β.")),
                    Paragraph(Text(
                        "The restriction β ≥ 0 is necessary for uniform nonnegativity. The open "
                        + "box with widths (1, 1, 0, 0) has four vertices, four links and one plaquette. "
                        + "For its unit rectangle the empty chain is the unique closed surface and "
                        + "the single plaquette is the unique perimeter filling. The surface ratio "
                        + "is therefore tanh(β)/1 for all real β, negative for every β < 0 and "
                        + "equal to the minimal-filling upper bound for every β ≥ 0. These counts "
                        + "follow by enumerating the cells and the two binary chains of this box.")),
                    Paragraph(Text(
                        "At β = 0 every nonempty surface has zero weight. For positive area the "
                        + "expectation and its upper bound are zero. At zero area the only "
                        + "inclusion-minimal filling is the empty chain, the expectation is one "
                        + "for every real β, and the upper bound at nonnegative coupling is one."))),
                DescribeRole.Theorem))));
}
