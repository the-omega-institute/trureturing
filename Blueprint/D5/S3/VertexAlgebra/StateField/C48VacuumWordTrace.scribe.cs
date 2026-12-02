using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48VacuumWordTraceDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string title, string statement, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("c48-vacuum-word-trace-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Vacuum Virasoro words and their grade-three trace",
        H("Vacuum Virasoro words and their grade-three trace"),
        Blocks(
            Paragraph(Text("Work in a complex state-field vertex algebra F and write L_m for the conformal state's mode at index m+1. The Virasoro commutator uses central charge 48. Source: the c=48 research checkpoint d4bd775d9401ff077706315ede318025a6cf04b7, C48VacuumWordTrace.lean.")),
            DescribeDeclaration("descendant", "Virasoro word on a state",
                "Each integer entry r contributes the Virasoro mode L_{−r} in the ordered product applied to the given state x. The empty list gives x.",
                DescribeRole.Definition),
            DescribeDeclaration("vacuum_mode_apply", "Modes of the vacuum field",
                "The jth mode of the vacuum field acts on every state as the identity if j=−1 and as zero otherwise."),
            DescribeDeclaration("descendant_vacuum_eq_word", "Vacuum specialization",
                "Taking x to be the vacuum gives the vacuum word of C48VacuumWard by recursion on the list."),
            DescribeDeclaration("descendantLevel", "Descendant level",
                "The level d submodule is the complex span of the words on x with every entry r strictly positive and the entries summing to d.",
                DescribeRole.Definition),
            DescribeDeclaration("descendantLevel_eq_span_ordered", "Ordered vacuum word span",
                "Under the Virasoro commutator the vacuum descendant level d equals the span of words with entries greater than one, ordered weakly decreasingly and summing to d. Swapping adjacent negative modes changes a word by a scalar multiple of a shorter word of the same weight. Induction on word length orders the list. A final L₋₁ kills the vacuum."),
            DescribeDeclaration("descendantLevel_eq_span_word_family", "Spanning family of vacuum words",
                "Assume the Virasoro commutator. A family of lists with entries greater than one and total weight d spans the vacuum descendant level if it covers every weakly decreasing such list."),
            DescribeDeclaration("finiteDimensional_descendantLevel", "Finite-dimensional descendant level",
                "For every integer d and state x, the descendant level d is finite dimensional. Positivity bounds word length and each entry by d for every nonempty word, and these bounds put the spanning set inside the image of a finite set of lists."),
            DescribeDeclaration("virasoro_mode_mem_descendantLevel", "Virasoro action on descendant levels",
                "Assume the Virasoro commutator, that all strictly positive L_m kill x and that L₀x=h x. Applying L_m to level d descendants of x gives a descendant of level d−m. The commutator moves L_m past the first creation mode and splits the action into the passed-mode, commutator and central terms."),
            DescribeDeclaration("borcherds_iterate_zero", "Ordinary Borcherds iterate",
                "Setting the first index of the Borcherds identity to zero gives the ordinary iterate formula for the jth mode of a_k u acting on x, with the supported signed binomial sum of the two ordered products."),
            DescribeDeclaration("vacuumWord_mode_mem_descendantLevel", "Vacuum-word action on descendants",
                "Under the Virasoro commutator and highest-weight conditions on x, mode j of a vacuum word with index sum w maps descendant level d of x into level d+w−j−1. The iterate formula and Virasoro action put both terms of every summand in the same level."),
            DescribeDeclaration("primaryEigenvalue", "Primary zero-mode scalar",
                "The empty vacuum word has scalar one. Prepending index r to a word of sum w multiplies its scalar by (−1)^r(w+3(r−1)).",
                DescribeRole.Definition),
            DescribeDeclaration("primaryEigenvalueAt", "Primary zero-mode scalar at weight p",
                "The empty vacuum word has scalar one. At complex weight p, prepending an index r to a word of sum w multiplies its scalar by (−1)^r(w+p(r−1)).",
                DescribeRole.Definition),
            DescribeDeclaration("vacuumWord_zero_mode_on_primary_at", "Vacuum-word zero-mode action on a highest-weight vector",
                "Assume the Virasoro commutator, translation L₋₁, that positive Virasoro modes kill x, and L₀x=px. A vacuum word of index sum w with all entries greater than one has mode w−1 acting on x by the scalar primaryEigenvalueAt p. Modes with index at least w land in negative descendant levels and vanish. The iterate then reduces to the translation and L₀ terms."),
            DescribeDeclaration("vacuumWord_zero_mode_on_primary", "Zero mode on a weight-three primary",
                "Assume the Virasoro commutator, translation L₋₁, that strictly positive Virasoro modes kill x, and L₀x=3x. For a vacuum word of index sum w with all entries greater than one, mode w−1 acts on x by the integer primary scalar. The descendant action shows that every mode j ≥ w of the word kills x. This vanishing and the highest-weight conditions leave two terms in the iterate recurrence."),
            DescribeDeclaration("vacuumWord_trace_grade_three", "Grade-three zero-mode trace",
                "Assume the Virasoro commutator, translation L₋₁ and a complex linear equivalence from P × ℂ onto grade three, with P finite dimensional and coordinates i(p)+aL₋₃1 for a linear map i into weight-three highest-weight states. For a homogeneous vacuum word of weight w with entries greater than one, the trace of its zero mode on grade three is the vacuum diagonal entry in these coordinates plus dim(P) times the primary scalar. Conjugating by the equivalence gives a scalar primary block and the vacuum column. The off-diagonal term has trace zero."),
            DescribeDeclaration("zero_mode_on_vacuum_descendant", "Zero mode on the vacuum descendant",
                "Let the conformal state have grade two and u have weight w≥4, with grade one zero and grade zero the vacuum line. Skew symmetry gives u_(w−1)L₋₃1 as (−1)^w times [−(w−1)L_(w−3)u + w T L_(w−2)u], where T is translation. Every further term vanishes by the grading and translation of the vacuum."),
            DescribeDeclaration("zero_mode_vacuum_coordinate", "Vacuum diagonal entry by Ward pairings",
                "Assume a grade-three equivalence with coordinates i(p)+aL₋₃1, L₃i(p)=0, the Virasoro commutator, translation L₋₁, the grading conditions of the preceding result, and a linear functional γ with γ(1)=1. The vacuum diagonal entry of the zero mode of u is (−1)^w times [−(w−1)γ(L₃L_(w−3)u)/96 + wγ(L₂L_(w−2)u)/24]. Applying L₃ reads the coordinate because L₃L₋₃1=96·1, and commuting L₃ through translation gives the second coefficient."))));
}
