using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutations;

internal sealed class KoshkinLeePanmagicSpanDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/koshkinlee2025panmagic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The affine panmagic span fills the real panmagic space exactly at prime Pólya orders.",
        H("The affine panmagic rank"),
        Blocks(
            Node("IsPolya", "Pólya order", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source),
                All("n", Nat, Seq(Call("IsPolya", N), Sp, Iff, Sp, PolyaConditions)),
                "A Pólya order exceeds one and is coprime to six."),
            Node("IsPanmagic", "Real panmagic matrices", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source), PanmagicDefinition(),
                "ZMod(n) is the ring of residues modulo n. The same real sum applies to every row, column, difference diagonal and sum diagonal."),
            Node("affinePermutation", "Affine permutations", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                AffineParameters(All("j", Residues, Seq(
                    Call("affinePermutation", N, A, B), Open, J, Close, Sp, Eq, Sp, A, J, Plus, B))),
                "The unit slope acts by multiplication, followed by translation by the intercept."),
            Node("affineMatrix", "Affine permutation matrices", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                AffineParameters(All("j", Residues, Seq(Call("affineMatrix", N, A, B),
                    Seq(F.Id("e"), Underscore, Grp(J)), Sp, Eq, Sp,
                    F.Id("e"), Underscore, Grp(Call("affinePermutation", N, A, B), Open, J, Close)))),
                "The column indexed by j is the standard basis vector at the image of j, as in Koshkin and Lee’s convention."),
            Node("affinePanmagicMatrices", "The affine panmagic generators", DescribeRole.Definition,
                AssessedProvenance.FromRepo(Source),
                PositiveOrder(All("M", Matrices, Seq(
                    F.Id("M"), Sp, InMacro, Sp, Call("affinePanmagicMatrices", N), Sp, Iff, Sp,
                    ExistsOver("a", Units, ExistsOver("b", Residues, Seq(
                        F.Id("M"), Sp, Eq, Sp, Call("affineMatrix", N, A, B), Sp, Land, Sp,
                        IsPanmagic)))))),
                "The generating set consists of the affine permutation matrices satisfying the panmagic condition."),
            Node("affineSpan", "The real affine span", DescribeRole.Definition, AssessedProvenance.FromRepo(Source),
                PositiveOrder(Seq(Call("affineSpan", N), Sp, Eq, Sp,
                    Operatorname, Grp(F.Id("span")), Underscore, Grp(Real),
                    Open, Call("affinePanmagicMatrices", N), Close)),
                "The span uses arbitrary real coefficients."),
            Node("claim", "Affirmative affine alternative", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                Seq(F.Id("claim"), Sp, Iff, Sp, Parens(AffineAlternative)),
                "Koshkin and Lee ask in Section 8 (arXiv PDF page 16) whether this is possible. “it is a priori possible that panmagic permutation matrices (or already affine ones) span the entire space of panmagic squares for Polya n. Do they?” The affine clause is encoded over the reals."),
            Node("affine_span_rank_formula", "Rank over the reals", DescribeRole.Theorem,
                AssessedProvenance.FromRepo(Source),
                AtPolyaOrder(Seq(Operatorname, Grp(F.Id("finrank")), Underscore, Grp(Real),
                    Open, Call("affineSpan", N), Close, Sp, Eq, Sp,
                    Prod, Underscore, Grp(F.Id("p"), Sp, InMacro, Sp, Call("primeFactors", N)),
                    Sp, Call("localFactor", F.Id("p"), Call("factorization", N, F.Id("p"))))),
                "Fourier inversion over the intercept identifies the span with the modes whose column frequency equals minus the slope times the row frequency. Each local factor counts the zero frequency and the successive valuations of the row frequency. The exponent is the multiplicity of the prime in the order. The Chinese remainder theorem multiplies the local counts."),
            Node("affine_spans_iff_prime", "Prime-order characterization", DescribeRole.Theorem,
                AssessedProvenance.FromRepo(Source),
                AtPolyaOrder(Parens(Seq(Parens(Spanning), Sp, Iff, Sp, Call("Prime", N)))),
                "The full space permits the zero pair and pairs for which both frequencies, their sum and their difference are nonzero. Over a prime residue field each allowed nonzero pair gives a slope with both neighbors invertible. In composite orders the prime-power factors give strict affine rank loss against the full dimension."),
            Node("result", "Order 25 refutes the affine alternative", DescribeRole.Theorem,
                AssessedProvenance.FromRepo(Source), new Formula.Not(Parens(AffineAlternative)),
                "Substituting order 25 into the prime-order characterization refutes the universal assertion. The uniform affine rank formula evaluates to 209. The full space has dimension 529 because the four forbidden frequency lines meet pairwise only at the origin. The span of all panmagic permutations at composite orders remains unresolved here.",
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("koshkin-lee-affine-panmagic-span"), ResolutionKind.Refuted))),
        []));

    private static Formula N => F.Id("n");
    private static Formula A => F.Id("a");
    private static Formula B => F.Id("b");
    private static Formula J => F.Id("j");
    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Residues => Call("ZMod", N);
    private static Formula Units => Seq(Residues, Caret, Grp(Times));
    private static Formula Matrices => Call("Matrix", Residues, Residues, Real);
    private static Formula IsPanmagic => Call("IsPanmagic", N, F.Id("M"));

    private static Formula PolyaConditions => Seq(
        D(1), Sp, Lt, Sp, N, Sp, Land, Sp,
        new Formula.Not(Parens(Seq(D(2), Sp, Mid, Sp, N))), Sp, Land, Sp,
        new Formula.Not(Parens(Seq(D(3), Sp, Mid, Sp, N))));

    private static Formula PositiveOrder(Formula body) =>
        All("n", Nat, Seq(N, Sp, Neq, Sp, D(0), Sp, Implies, Sp, body));

    private static Formula AtPolyaOrder(Formula body) =>
        All("n", Nat, Seq(Call("IsPolya", N), Sp, Implies, Sp, body));

    private static Formula AffineParameters(Formula body) =>
        All("n", Nat, All("a", Units, All("b", Residues, body)));

    private static Formula Spanning => All("M", Matrices,
        Parens(Seq(F.Id("M"), Sp, InMacro, Sp, Call("affineSpan", N), Sp, Iff, Sp, IsPanmagic)));

    private static Formula AffineAlternative =>
        All("n", Nat, Seq(Parens(PolyaConditions), Sp, Implies, Sp, Spanning));

    private static Formula PanmagicDefinition()
    {
        Formula i = F.Id("i"), k = F.Id("k");
        return PositiveOrder(All("M", Matrices, Seq(IsPanmagic, Sp, Iff, Sp,
            ExistsOver("c", Real, Seq(
                LineSum("i", "j", i, J), Sp, Land, Sp,
                LineSum("j", "i", i, J), Sp, Land, Sp,
                LineSum("k", "i", i, Seq(i, Minus, k)), Sp, Land, Sp,
                LineSum("k", "i", i, Seq(k, Minus, i)))))));
    }

    private static Formula LineSum(string line, string index, Formula row, Formula column) =>
        Parens(All(line, Residues, Seq(Sum, Underscore,
            Grp(F.Id(index), Sp, InMacro, Sp, Residues), Sp,
            Call("M", row, column), Sp, Eq, Sp, F.Id("c"))));

    private static Formula Parens(Formula body) => Seq(Open, body, Close);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula ExistsOver(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static DocumentBlock Node(string declaration, string title, DescribeRole role,
        AssessedProvenance provenance, Formula formula, string prose,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("koshkin-lee-panmagic-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);
}
