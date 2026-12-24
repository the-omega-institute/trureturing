using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permanental;

internal sealed class WeightedPermutationSumsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permanental/WeightedPermutationSums.";
    private static readonly LibraryNoteRef JafariMadadi =
        LibraryNoteRef.Create("D5/L/Algebra/jafarimadadi2023generalized");
    private static readonly LibraryNoteRef SanguanwongRodtes =
        LibraryNoteRef.Create("D5/L/Algebra/sanguanwongrodtes2019equality");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The weightings of the products over permutations that are invariant under row additions, or multiplicative, "
        + "are the multiples, respectively the idempotent multiples, of the sign.",
        H("Weighted permutation sums, row operations and products"),
        Blocks(
            Describe.Lean(DescribeId.Create("weighted-permutation-sum"),
                DeclarationHandle.Create(Prefix + "weightedPermSum"), H("The weighted permutation sum"),
                StatementSource.FromAuthor(Disp(DefinitionFormula())), AssessedProvenance.FromLiterature(JafariMadadi),
                Blocks(Paragraph(Text("Let R be a commutative ring, n a natural number and f a function from the permutations of n letters to R. "
                    + "Row k contributes its entry in the column σ(k). The sign as weight gives the determinant, and the constant weight 1 gives "
                    + "the permanent. For complex matrices this is the generalized matrix function of Jafari and Madadi, who allow an arbitrary "
                    + "function on a subgroup of the symmetric group. Extending the function by zero gives a weight on all permutations. Here the "
                    + "entries and weights lie in any commutative ring."))), DescribeRole.Definition),
            Theorem("weighted-permutation-sum-one-row", "weightedPermSum_rowAdd_invariant_iff", "One row operation",
                RowFormula(),
                "Here updateRow(A, i, v) is A with row i replaced by v, swap(i, j) is the transposition, and the product "
                + "σ swap(i, j) applies the transposition first.",
                "The sum is linear in row i, so the operation changes it by t times its value on the matrix in which row i is replaced by row j. "
                + "For the forward direction take the matrix whose row k is the indicator of the columns σ(k) and σ(swap(i, j)(k)). Its rows i and j "
                + "agree, so the replacement does nothing, and exactly the two permutations σ and σ swap(i, j) are supported on it. Its weighted sum is "
                + "therefore f(σ) + f(σ swap(i, j)). Conversely, when rows i and j agree, σ and σ swap(i, j) have equal products, and this pairing has no "
                + "fixed point, so the terms cancel in pairs. No division by 2 is used. The hypothesis that i and j differ is needed: for i = j the "
                + "operation multiplies row i by 1 + t, and for one letter over the integers modulo 2 with f(1) = 1 and t = 1 the right-hand "
                + "condition holds because 2 = 0, while the sum of the matrix (1) changes from 1 to 0."),
            Theorem("weighted-permutation-sum-all-rows", "weightedPermSum_rowAdd_invariant_all_iff", "All row additions",
                AllRowsFormula(),
                "The scalar c is the value of f at the identity.",
                "By the one-row criterion with t = 1, invariance says that multiplying a permutation on the right by any transposition changes the sign "
                + "of f. Every permutation is a product of transpositions, so induction gives f(σ) = f(1) sign(σ). Conversely, the multiples of the "
                + "sign satisfy every one-row criterion. For n at most 1 there are no operations and every f is a multiple of the sign. "
                + "The criterion is a form of the classical uniqueness of the determinant among alternating multilinear functions of the rows. "
                + "Invariance under all row additions makes the sum vanish on matrices with two equal rows."),
            Theorem("weighted-permutation-sum-products", "weightedPermSum_mul_iff", "Products of matrices",
                ProductFormula(),
                "In the multiplicative case the weighted sum is e times the determinant.",
                "Put e = f(1), the value at the identity matrix. Multiplicativity gives e e = e and shows that multiplying by e fixes every value. "
                + "For distinct i and j, only the identity permutation is supported on the matrix obtained from the identity by adding row j to row i, so its "
                + "value is e. Multiplying by this matrix on the left is the row addition, hence the sum is invariant under all row additions and f is "
                + "a multiple of the sign, with factor f(1) = e. The converse is multiplicativity of the determinant together with e e = e. Idempotence "
                + "cannot be dropped: over the integers modulo 4, twice the determinant takes the value 2 at the identity, and 2 is not 2 times 2. "
                + "Close results are known for complex matrices, and no novelty is claimed. For a character of a subgroup as weight, Sanguanwong and "
                + "Rodtes show that multiplicativity on symmetric matrices already forces the determinant. Jafari and Madadi prove this for every "
                + "nonzero weight function on a subgroup (Corollary 4.8). Their hypotheses use fewer matrices. The statement here instead allows every "
                + "commutative ring, where the idempotent factor e appears.",
                AssessedProvenance.FromRepo(SanguanwongRodtes, JafariMadadi)),
            Theorem("weighted-permutation-sum-permanent", "permanent_rowAdd_mul_tfae", "The permanent",
                PermanentFormula(),
                "The operator TFAE says that the listed statements are pairwise equivalent. The permanent is the standard one, the sum over all "
                + "permutations of the products of entries.",
                "The permanent is the weighted sum with constant weight 1. The one-row criterion reads 1 + 1 = 0 for any pair of distinct rows. "
                + "If the permanent is multiplicative then the constant 1 is a multiple of the sign, and comparing the identity with a transposition gives "
                + "1 = -1. If 2 = 0 the sign is constantly 1 in R, so the product criterion applies with e = 1. Two rows are needed: for n at most 1 "
                + "the permanent equals the determinant over every ring, so it is multiplicative without 2 = 0. "
                + "That the permanent and the determinant agree when 2 = 0 is standard."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, Formula formula, string notation, string proof,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(notation)), Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula X(string name) => F.Id(name);
    private static Formula Word(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Nat => Seq(Mathbb, Grp(X("N")));
    private static Formula FinN => Call("Fin", X("n"));
    private static Formula PermN => Call("Perm", FinN);
    private static Formula MatN => Call("Matrix", FinN, FinN, X("R"));
    private static Formula Sig => F.SigmaLower;
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Word(name), [.. args]);
    private static Formula App(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Implies, Par(b));
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.And, Par(b));
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Iff, Par(b));
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Distinct(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);

    private static Formula AllSigma(Formula body) => Seq(Forall, Sp, Sig, InMacro, Sp, PermN, Comma, Sp, body);
    private static Formula Weights => new Formula.TypeArrow(PermN, X("R"));
    private static Formula Setting(Formula body) => All("R", Word("CommRing"), All("n", Nat, body));
    private static Formula WeightedSetting(Formula body) => Setting(All("f", Weights, body));
    private static Formula D_f(Formula matrix) => App(new Formula.Subscript(X("d"), X("f")), matrix);
    private static Formula Row(string index) => new Formula.Subscript(X("A"), X(index));
    private static Formula Added(Formula multiple) => Call("updateRow", X("A"), X("i"), Seq(Row("i"), Plus, multiple));
    private static Formula SignMultiple(string scalar) =>
        AllSigma(Equal(App(X("f"), Sig), Seq(X(scalar), Sp, Call("sign", Sig))));

    private static Formula DefinitionFormula() => WeightedSetting(All("A", MatN, Equal(D_f(X("A")),
        Seq(new Formula.Subscript(Sum, Seq(Sig, InMacro, Sp, PermN)), Sp, App(X("f"), Sig), Sp,
            new Formula.Subscript(Prod, Seq(X("k"), InMacro, Sp, FinN)), Sp,
            new Formula.Subscript(X("A"), Seq(X("k"), Comma, App(Sig, X("k"))))))));

    private static Formula RowFormula() => WeightedSetting(All("i", FinN, All("j", FinN, Imp(Distinct(X("i"), X("j")),
        All("t", X("R"), Iff(
            All("A", MatN, Equal(D_f(Added(Seq(X("t"), Sp, Row("j")))), D_f(X("A")))),
            AllSigma(Equal(Seq(X("t"), Par(Seq(App(X("f"), Sig), Plus,
                App(X("f"), Seq(Sig, Sp, Call("swap", X("i"), X("j"))))))), D(0)))))))));

    private static Formula AllRowsFormula() => WeightedSetting(Iff(
        All("i", FinN, All("j", FinN, Imp(Distinct(X("i"), X("j")),
            All("A", MatN, Equal(D_f(Added(Row("j"))), D_f(X("A"))))))),
        Some("c", X("R"), SignMultiple("c"))));

    private static Formula ProductFormula() => WeightedSetting(Iff(
        All("A", MatN, All("B", MatN, Equal(D_f(Seq(X("A"), Sp, X("B"))), Seq(D_f(X("A")), Sp, D_f(X("B")))))),
        Some("e", X("R"), And(Equal(Seq(X("e"), Sp, X("e")), X("e")), SignMultiple("e")))));

    private static Formula PermanentFormula()
    {
        Formula invariant = All("A", MatN, Equal(Call("permanent", Added(Row("j"))), Call("permanent", X("A"))));
        return Setting(Imp(new Formula.Relation(D(2), FormulaRelationOperator.LessThanOrEqual, X("n")),
            Call("TFAE",
                Some("i", FinN, Some("j", FinN, And(Distinct(X("i"), X("j")), invariant))),
                All("i", FinN, All("j", FinN, Imp(Distinct(X("i"), X("j")), invariant))),
                All("A", MatN, All("B", MatN, Equal(Call("permanent", Seq(X("A"), Sp, X("B"))),
                    Seq(Call("permanent", X("A")), Sp, Call("permanent", X("B")))))),
                Equal(D(2), D(0)))));
    }
}
