using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Ising;

internal sealed class IsingJointGradedGenerationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite joint generation by strictly negative modes of a graded Ising family.",
        H("Joint Graded Ising Generation"),
        Blocks(
            Paragraph(Text("Let Lₚ(n) be complex linear endomorphisms indexed by an axis p in I and an integer n, "
                + "and let G(e) denote the grade of integer degree e. The shift law sends G(e) into "
                + "G(e − n) under Lₚ(n). On a complex inner-product space, the adjoint law pairs "
                + "Lₚ(n) with Lₚ(−n).")),
            Entry("ising-joint-allowed-weight", "IsIsingWeight", "Ising weights",
                "An Ising weight is 0, 1/2, or 1/16.", DescribeRole.Definition),
            Entry("ising-joint-weight-from-cubic", "of_cubic", "Weights from the cubic",
                "If h(2h − 1)(16h − 1) = 0 for a complex h, then h is an Ising weight."),
            Entry("ising-joint-highest-weight", "IsJointHighestWeight", "Joint highest weight",
                "The vector x is nonzero, Lₚ(0)x = h(p)·x for every p, and every positive mode of every "
                + "axis kills x.", DescribeRole.Definition),
            Entry("ising-joint-negative-mode-span", "negativeModeSpan", "Span under strictly negative modes",
                "Take the least complex submodule containing S and stable under Lₚ(n) for every p and n < 0.",
                DescribeRole.Definition),
            Entry("ising-joint-negative-mode-span-contains", "subset_negativeModeSpan", "Contains the generators",
                "Every element of S belongs to its negative-mode span."),
            Entry("ising-joint-negative-mode-span-stable", "negativeModeSpan_closed", "Stable under negative modes",
                "For every p and n < 0, Lₚ(n) preserves the negative-mode span of S."),
            Entry("ising-joint-negative-mode-span-minimal", "negativeModeSpan_le", "Least stable submodule",
                "If U contains S and every strictly negative mode preserves U, the negative-mode span "
                + "of S is contained in U."),
            Entry("ising-joint-degree-bound", "jointHighestWeight_degree_le", "Degree bound",
                "Assume the axis index set I is finite, the sum of zero modes acts as d on each G(d), "
                + "and every axis satisfies the Ising cubic. A joint highest-weight vector in G(d) "
                + "then satisfies 2d ≤ |I|."),
            Paragraph(Text("For the next two results take a complex inner-product space and a finite axis "
                + "index set. The zero modes commute pairwise and each preserves the common kernel of all "
                + "positive modes. The shift and adjoint laws hold and every axis satisfies the Ising cubic.")),
            Entry("ising-joint-grade-split", "jointHighestWeight_grade_split", "Descendants and highest weights",
                "If G(d) is finite dimensional, it is contained in the sum of the submodules "
                + "Lₚ(−n)G(d − n) over p and n > 0 and the span of joint highest-weight vectors "
                + "in G(d) whose axis weights are all Ising weights."),
            Entry("ising-joint-finite-generation", "exists_finite_jointHighestWeight_negativeModeSpan",
                "Finite generation by negative modes",
                "Assume all nonnegative grades are finite dimensional and algebraically span the carrier, "
                + "negative grades vanish, and the sum of the zero modes acts as d on G(d). Along with "
                + "the preceding shift, adjoint, zero-mode commutation, kernel preservation, and cubic "
                + "hypotheses, this gives a finite set S whose negative-mode span is the entire carrier. "
                + "Each generator lies in a grade d ≥ 0 with 2d ≤ |I| and has joint highest weight "
                + "with an Ising weight at every axis."))));

    private static DocumentBlock Entry(string id, string declaration, string heading, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
