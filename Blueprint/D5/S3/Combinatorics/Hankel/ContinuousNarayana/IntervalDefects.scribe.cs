using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hankel.ContinuousNarayana;

internal sealed class IntervalDefectsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects";
    private static readonly LibraryNoteRef Zeng = LibraryNoteRef.Create("D5/L/Algebra/zeng2026continuous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Telescoping against a leading reference gives a finite scalar recurrence for every interval coefficient.",
        H("Interval continuants and their defects"),
        Blocks(
            Definition("intervalContinuant", "Continuant from the right endpoint",
                "Write K(s,n) for the actual continuant on vertices [s,s + n) with real edge weights b. Then K(s,0) = 1, K(s,1) = 1 + X, and K(s,n + 2) = (1 + X)·K(s,n + 1) − X·C(b(s + n + 1))·K(s,n). Edge h joins h − 1 and h, and C embeds a real scalar as a constant polynomial."),
            Theorem("intervalContinuant_step_left", "Equivalent expansion from the left endpoint",
                "For every s and n, K(s,n + 2) = (1 + X)·K(s + 1,n + 1) − X·C(b(s + 1))·K(s + 2,n)."),
            Definition("leadingReference", "Leading reference continuant",
                "Write E(n) for the length-n interval continuant started at vertex zero using the reference weights a in place of b."),
            Theorem("leadingReference_step", "Leading reference recurrence",
                "For any real reference sequence a, E(n + 2) = (1 + X)·E(n + 1) − X·C(a(n + 1))·E(n)."),
            Theorem("intervalContinuant_telescope", "Telescoping against the reference",
                "For length n + 1 the continuant is E(n + 1) plus a sum over 0 ≤ i < n. Its summand is X·C(a(i + 1) − b(s + i + 1))·E(i)·K(s + i + 2,n − (i + 1)). The selected edge joins s + i and s + i + 1, so the remaining interval starts at s + i + 2. This is Zeng's Lemma 2.1 with the reference indices starting afresh at the left endpoint.",
                AssessedProvenance.FromLiterature(Zeng)),
            Definition("resetReference", "Recursion on the first chosen edge",
                "Write T(s,n) for the reset sum with weights a and b. Its empty-interval value is one. At length n + 1 use the telescoping sum with T in place of K on the suffix. The leading term E(n + 1) selects no edge. Iteration selects edges with disjoint endpoints and restarts the reference indices at each new suffix."),
            Theorem("intervalContinuant_eq_resetReference", "Equality with the actual continuant",
                "For arbitrary real a and b and every s and n, K(s,n) = T(s,n), including n = 0."),
            Theorem("coeff_resetReference_succ_zero", "Constant coefficient",
                "At length n + 1, the degree-zero coefficient of T(s,n + 1) is the degree-zero coefficient of E(n + 1). Every chosen-edge term carries a factor X."),
            Theorem("coeff_resetReference_succ_succ", "Coefficient convolution after a chosen edge",
                "At degree d + 1 and length n + 1, start with the degree-(d + 1) coefficient of E(n + 1). For each 0 ≤ i < n, add a(i + 1) − b(s + i + 1) times the sum over natural p + q = d of the degree-p coefficient of E(i) times the degree-q coefficient of T(s + i + 2,n − (i + 1)). The factor X uses one degree."),
            Definition("resetReferenceCoeff", "Scalar recursion with a reference table",
                "For a table e(m,d), write U(s,n,d) for the scalar reset formula. At n = 0 its value is one for d = 0 and zero otherwise. At positive length n + 1 and degree zero it is e(n + 1,0). At degree d + 1 it is e(n + 1,d + 1) plus, for each 0 ≤ i < n, the defect a(i + 1) − b(s + i + 1) times the sum of e(i,p)·U(s + i + 2,n − (i + 1),q) over all natural p + q = d."),
            Theorem("coeff_intervalContinuant_eq_resetReferenceCoeff", "All interval coefficients",
                "If e(m,d) is the degree-d coefficient of E(m) for all m and d, the degree-d coefficient of K(s,n) equals U(s,n,d) for all natural s, n and d. The identity includes the empty interval and degrees beyond the polynomial's support."),
            Theorem("coeff_resetReference_nonneg", "Nonnegative reset coefficients",
                "Assume every coefficient of E(m) is nonnegative for m ≤ n, and b(h) ≤ a(h − u) whenever s ≤ u < h < s + n. Then every coefficient of T(s,n) is nonnegative. The dominance condition applies at each suffix start u and includes exactly the eligible edge positions."),
            Theorem("coeff_intervalContinuant_nonneg", "Nonnegative actual interval coefficients",
                "Under the same reference coefficient and suffix dominance hypotheses, every coefficient of K(s,n) is nonnegative by its equality with T(s,n)."))));

    private static DocumentBlock Definition(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Definition, null);

    private static DocumentBlock Theorem(string declaration, string title, string statement,
        AssessedProvenance? provenance = null) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Theorem, provenance);

    private static DocumentBlock DescribeDeclaration(string declaration, string title, string statement,
        DescribeRole role, AssessedProvenance? provenance) =>
        Describe.Lean(DescribeId.Create("continuous-narayana-interval-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration), H(title), StatementSource.WithoutFormula(),
            provenance ?? AssessedProvenance.FromRepo(Zeng), Blocks(Paragraph(Text(statement))), role);
}
