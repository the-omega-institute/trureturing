using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class DarsesSupportedTargetsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/DarsesSupportedTargets.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unit-supported targets approach a finite fractional-reciprocal combination with positive and strictly decreasing distances to the successive half-line spans.",
        H("Supported targets for the Darses model"),
        Blocks(
            Paragraph(Text(
                "Work in real L²(0,∞) for Lebesgue measure. Let e_k(t)={1/(kt)} for k≥1 and "
                + "let V_j=span(e_1,…,e_j) for every natural j, with V_0={0}. The target family "
                + "supplies the strict Gram comparison and product limit in Darses's question.")),
            Node("support", "mem_supported_iff", "The supported subspace",
                "A real half-line L² vector belongs to the supported subspace exactly when it vanishes "
                + "almost everywhere outside (0,1). The subspace is complete because it is the kernel "
                + "of the continuous restriction to the complement of (0,1)."),
            Node("limit-target", "q", "The finite target",
                "The half-line vector q is e_1−2e_2. The two terms cancel for t>1, so q belongs to "
                + "the supported subspace. On (1/2,1) it equals −1 almost everywhere.",
                DescribeRole.Definition),
            Node("limit-target-span", "q_mem_shell", "The second span contains the limiting target",
                "The vector q belongs to V_2 and lies outside V_1. Indeed, a multiple of e_1 equal to q "
                + "would have to vanish on the tail and hence have coefficient zero, which is impossible "
                + "on (1/2,1). In particular its distance to the closed subspace V_1 is positive."),
            Node("next-generator", "generator_not_mem", "Each new dilation enlarges the span",
                "For every natural j, e_(j+1) lies outside V_j. A real dependence would give a "
                + "complex dependence of the same actual half-line vectors, excluded by injectivity "
                + "of finite fractional-reciprocal synthesis."),
            Node("targets-limit", "targets_tendsto", "Supported approximants converge to q",
                "There is a chosen sequence f_m in the supported subspace whose images in real "
                + "L²(0,∞) converge in norm to q. The construction selects f_m at distance less "
                + "than 1/(m+1) from q."),
            Node("targets-distance", "targets_squaredDistance", "Every step strictly decreases distance",
                "For every pair of natural numbers m and j, d(f_m,V_j)²>0 and "
                + "d(f_m,V_(j+1))²<d(f_m,V_j)² in the full half-line space. In the supported subspace, "
                + "the preimages of the finite spans and the kernels of the pairings against the new "
                + "orthogonal directions are proper closed subspaces. The new directions have nonzero "
                + "restrictions to (0,1). By the Baire theorem their countable union has dense complement. "
                + "Avoiding the spans makes the distances positive, and the nonzero pairing makes "
                + "orthogonal projection onto the next span strictly improve the distance.",
                provenance: AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Weil/darses2026pnb"))),
            Node("target-mellin-nonvanishing", "mellin_integral_ne_zero_of_RH",
                "The finite target has nonzero Mellin integral under RH",
                "Given hRH of type RiemannHypothesis and s with 1/2<Re(s)<1, the integral of "
                + "q(t)t^(s−1) on (0,1) is nonzero. The fractional-reciprocal Mellin identity and "
                + "linearity give (2(1/2)^s−1) ζ(s)/s, where 2(1/2)^s=2^(1−s) has modulus greater "
                + "than one. The supplied hRH excludes ζ(s)=0 there. The Darses model supplies hRH "
                + "using the frozen riemannHypothesis from D5.S3.Zeros.GRH for condition (4)."))));

    private static DocumentBlock.Describe Node(string id, string name, string title, string statement,
        DescribeRole role = DescribeRole.Theorem, AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create("darses-" + id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), role);
}
