using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hankel.ContinuousNarayana;

internal sealed class FactorTermsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms";
    private static readonly LibraryNoteRef Zeng = LibraryNoteRef.Create("D5/L/Algebra/zeng2026continuous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Monomial contributions to the shifted bordered factors of the output matrix.",
            "symbolic-bordered-factor-monomial-expansion"),
        H("Monomial contributions to bordered Jacobi factors"),
        Blocks(
            Definition("Contribution", "A monomial contribution",
                "A pair (d,w) consists of a natural degree d and a real scalar w. It represents w·X^d in ℝ[X]."),
            Definition("evalTerms", "Evaluate a contribution list",
                "Evaluate a finite list by summing its represented monomials. The empty list evaluates to zero and repeated entries contribute with their multiplicity."),
            Definition("mulTerms", "Multiply two lists",
                "Take one occurrence from each list, add their degrees, and multiply their scalars. Keep one entry per ordered pair of occurrences. An empty input gives an empty product list, and [(0,1)] acts as the unit."),
            Theorem("evalTerms_append", "Evaluation of concatenation",
                "Evaluation of the concatenation of any two lists is the sum of their evaluations."),
            Theorem("evalTerms_mul", "Evaluation of list multiplication",
                "Evaluation of the list product is the product of the two evaluations for arbitrary real scalars."),
            Theorem("mem_mulTerms", "Membership in a list product",
                "A pair t occurs in the product exactly when t = (d + e,w·v) for some (d,w) in the first list and (e,v) in the second list."),
            Definition("sumTerms", "Concatenate over a finite set",
                "For a finite set s of indices and a list assignment f, concatenate f(i) for i in s. Separate indices that produce equal entries contribute separate occurrences."),
            Theorem("evalTerms_sum", "Evaluation of a finite concatenation",
                "The concatenated list evaluates to the sum of the evaluations of f(i) over i in s."),
            Theorem("mem_sumTerms", "Membership in a finite concatenation",
                "An entry occurs in the concatenation exactly when it occurs in f(i) for some i in s."),
            Definition("peelFactorTerms", "Peeling on Jacobi indices",
                "For two increasing natural index tuples of length k, the empty pair of tuples has list [(0,1)]. " +
                "When the first row x is below the first column y in index order (x < y), delete both if y = x + 1 and return the empty list if y > x + 1. " +
                "When x > y, delete both and multiply by [(1,b(x))] if x = y + 1, and return the empty list if x > y + 1. " +
                "When x = y, multiply the supplied list for the maximal common initial consecutive run by the list obtained from the remaining tuples."),
            Theorem("eval_peelFactorTerms", "Evaluation of a peeled Jacobi minor",
                "For arbitrary real b, assume the supplied list for every start s and length n evaluates to the Jacobi continuant on vertices s through s + n − 1. Then the peeled list evaluates to the oriented Jacobi minor for every pair of increasing natural tuples of common length k."),
            Definition("borderedFactorTerms", "Peeling a shifted bordered factor",
                "For p in Fin M and increasing tuples in {0,…,M}, put o = M − (p + 1). Delete matched first indices below o in the identity block. An unmatched leading index below o gives the empty list. " +
                "Once both selections are in the border, a selected row o requires column o and removes that pair. If row o is absent, retain all remaining columns, including o when selected. " +
                "Translate the remaining row indices by subtracting o + 1 and the column indices by subtracting o, then apply the Jacobi peeling rules. Empty selections give [(0,1)]."),
            Theorem("eval_borderedFactorTerms", "Evaluation of a bordered factor minor",
                "For every real weight sequence b and every p in Fin M, supplying interval lists that evaluate to all Jacobi continuants makes the bordered list evaluate to the minor of the corresponding shifted factor."),
            Theorem("borderedFactorTerms_nonneg", "Termwise nonnegativity in a bordered factor",
                "Assume b(h) ≥ 0 at each positive h and every entry of every supplied interval list has nonnegative scalar. Then every entry in the bordered list has nonnegative scalar. This requires neither strict positivity nor a condition at h = 0."))));

    private static DocumentBlock Definition(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Definition, AssessedProvenance.FromRepo(Zeng));

    private static DocumentBlock Theorem(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Theorem, AssessedProvenance.FromRepo(Zeng));

    private static DocumentBlock DescribeDeclaration(string declaration, string title, string statement,
        DescribeRole role, AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("continuous-narayana-factor-" + declaration.Replace('_', '-').Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration), H(title), StatementSource.WithoutFormula(),
            provenance, Blocks(Paragraph(Text(statement))), role);
}
