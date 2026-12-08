using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid;

internal sealed class GridExactnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Face boundaries with the exterior set to zero identify restricted potential spaces with even edge spaces on "
        + "complementary labels.",
        H("Binary face potentials and even primal edge sets"),
        Blocks(
            Node("face-value", "Potential at a dual vertex", "faceValue",
                "A potential on bounded faces extends to all dual vertices by assigning zero to the exterior "
                + "and keeping its given value at each bounded face.",
                DescribeRole.Definition),
            Node("face-boundary", "Boundary of a face potential", "faceBoundary",
                "This linear map over the field with two elements sends a bounded-face potential to the "
                + "edge-label function that sums its extended values at the two dual endpoints.",
                DescribeRole.Definition),
            Node("face-boundary-apply", "Face boundary at one edge", "faceBoundary_apply",
                "For each bounded-face potential and black edge label, its boundary value is the sum in the "
                + "field with two elements of the two dual endpoint values supplied by faceValue.",
                DescribeRole.Theorem),
            Node("primal-divergence", "Divergence of edge coefficients", "primalDivergence",
                "Over the field with two elements, this linear map sends a function on black labels to the sum "
                + "of its incident coefficients at each primal vertex.",
                DescribeRole.Definition),
            Node("primal-divergence-apply", "Divergence at one vertex", "primalDivergence_apply",
                "For every binary edge function and primal vertex v, sum over all black labels. Each of a "
                + "label's two endpoints contributes the edge coefficient when it equals v and contributes zero "
                + "otherwise.",
                DescribeRole.Theorem),
            Node("extend-black", "Extension by zero on black labels", "extendBlack",
                "For a finite set T of black labels, this linear map extends a finitely supported binary "
                + "function on the subtype of labels in T to the full type of black labels by assigning zero "
                + "outside T.",
                DescribeRole.Definition),
            Node("extend-black-apply-mem", "Zero extension on a retained label", "extendBlack_apply_mem",
                "For a finitely supported binary function on T and any black label in T, evaluating its zero "
                + "extension gives the function's value at the corresponding element of the subtype.",
                DescribeRole.Theorem),
            Node("extend-black-apply-not-mem", "Zero extension outside the retained labels", "extendBlack_apply_notMem",
                "For a finitely supported binary function on T and any black label outside T, its zero "
                + "extension evaluates to zero.",
                DescribeRole.Theorem),
            Node("restricted-primal-divergence", "Divergence from a chosen set of labels", "restrictedPrimalDivergence",
                "Extend a finitely supported binary edge assignment on T by zero to all black labels and then "
                + "apply primalDivergence.",
                DescribeRole.Definition),
            Node("face-potential-kernel", "Potentials with zero boundary on selected labels", "FacePotentialKernel",
                "For a finite set S of black labels, take the kernel of the face-boundary map restricted to S. "
                + "The potential is on the full bounded-face rectangle and extends by zero at the exterior.",
                DescribeRole.Definition),
            Node("even-edges-on", "Even primal edge space on retained labels", "EvenEdgesOn",
                "For a finite set T of black labels, this is the kernel of restrictedPrimalDivergence on T. A "
                + "binary edge assignment belongs to it when every primal vertex has even incident sum.",
                DescribeRole.Definition),
            Node("mem-face-potential-kernel-iff", "Membership in the restricted face kernel", "mem_facePotentialKernel_iff",
                "A bounded-face potential belongs to FacePotentialKernel S exactly when its face boundary is "
                + "zero at every black label in S.",
                DescribeRole.Theorem),
            Node("finrank-face-potential-kernel", "Equal dimensions on complementary labels", "finrank_facePotentialKernel",
                "For every finite set S of black labels, the dimension of FacePotentialKernel S equals the "
                + "dimension of EvenEdgesOn on the complement of S, both over the field with two elements. Taking "
                + "the face boundary and restricting it to the complement realizes the correspondence.",
                DescribeRole.Theorem),
            Node("hole-face-potential-kernel", "Face potential kernel with a grounded hole", "HoleFacePotentialKernel",
                "For a finite set S of black labels and a bounded face z, take the kernel of evaluation at z on "
                + "FacePotentialKernel S.",
                DescribeRole.Definition),
            Node("mem-hole-face-potential-kernel-iff", "Membership in the grounded face kernel", "mem_holeFacePotentialKernel_iff",
                "For a potential already in FacePotentialKernel S, membership in HoleFacePotentialKernel S z is "
                + "equivalent to its value at z being zero.",
                DescribeRole.Theorem),
            Node("finrank-hole-face-potential-kernel-add-one-of-exists-ne-zero", "Dimension cost of grounding a face", "finrank_holeFacePotentialKernel_add_one_of_exists_ne_zero",
                "If some potential in FacePotentialKernel S has nonzero value at z, the dimension of "
                + "HoleFacePotentialKernel S z plus one equals the dimension of FacePotentialKernel S over the "
                + "field with two elements.",
                DescribeRole.Theorem),
            Node("exists-face-potential-kernel-ne-zero-of-dual-tail-bijection", "A supported dual bijection makes hole evaluation nonzero", "exists_facePotentialKernel_ne_zero_of_dual_tail_bijection",
                "Suppose a bijection from the subtype of labels in S onto the bounded faces other than z sends "
                + "each label to one of its two dual endpoints. Then some potential in FacePotentialKernel S is "
                + "nonzero at z. The proof follows the selected edges from each assigned face toward its opposite "
                + "endpoint and uses the indicator of reaching z.",
                DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
