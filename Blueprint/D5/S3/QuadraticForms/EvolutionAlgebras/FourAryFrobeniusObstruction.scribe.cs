using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class FourAryFrobeniusObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction";
    private const string Problem = "costoya-fernandez-ouaridi-viruel-2026-m-ary-evolution-embedding";
    private static readonly LibraryNoteRef Cfv =
        LibraryNoteRef.Create("D5/L/QuadraticForms/costoya2026commutative");
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static Formula X(string name) => F.Id(name);
    private static Formula Name(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Call(string name, params Formula[] arguments) => Apply(Name(name), arguments);
    private static Formula Parens(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula SomeInstance(Formula type, Formula body) =>
        Seq(Exists, Sp, OpenBracket, type, CloseBracket, Comma, Sp, body);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Compose(Formula left, Formula right) => Seq(left, Sp, Circ, Sp, right);

    private static Formula Symmetric(Formula product, Formula slots, Formula carrier)
    {
        var tuple = X("x");
        return All("sigma", Call("Perm", slots), All("x", new Formula.TypeArrow(slots, carrier),
            Eq(Apply(product, Compose(tuple, X("sigma"))), Apply(product, tuple))));
    }

    private static Formula ClaimBody()
    {
        var arity = X("m");
        var field = X("K");
        var source = X("V");
        var target = X("E");
        var index = X("I");
        var mu = X("mu");
        var nu = X("nu");
        var basis = X("b");
        var embedding = X("f");
        var tuple = X("t");
        var slots = Call("Fin", arity);
        var type = Name("Type");

        var mixed = Some("j", slots, Some("k", slots, Ne(Apply(tuple, X("j")), Apply(tuple, X("k")))));
        var natural = All("t", new Formula.TypeArrow(slots, index),
            Imp(Parens(mixed), Eq(Apply(nu, Compose(basis, tuple)), D(0))));
        var hasBasis = Some("I", new Formula.Subscript(type, D(2)),
            Some("b", Call("Basis", index, field, target), natural));
        var input = X("x");
        var preserves = All("x", new Formula.TypeArrow(slots, source),
            Eq(Apply(embedding, Apply(mu, input)), Apply(nu, Compose(embedding, input))));
        var hasEmbedding = Some("f", Call("LinearMap", field, source, target),
            And(Call("Injective", embedding), Parens(preserves)));

        var targetProduct = Some("nu", Call("Product", field, arity, target),
            And(Parens(Symmetric(nu, slots, target)), And(Parens(hasBasis), Parens(hasEmbedding))));
        var hasTarget = Some("E", new Formula.Subscript(type, D(1)),
            SomeInstance(Call("AddCommGroup", target), SomeInstance(Call("Module", field, target), targetProduct)));
        var sourceProduct = All("mu", Call("Product", field, arity, source),
            Imp(Parens(Symmetric(mu, slots, source)), Parens(hasTarget)));
        var sourceSpace = All("V", type, Instance(Call("AddCommGroup", source),
            Instance(Call("Module", field, source), Instance(Call("FiniteDimensional", field, source), sourceProduct))));
        var fieldScope = All("K", type, Instance(Call("Field", field),
            Imp(Ne(Parens(Seq(D(2), Sp, Colon, Sp, field)), D(0)), Parens(sourceSpace))));
        var arityBound = new Formula.Relation(D(2), FormulaRelationOperator.LessThanOrEqual, arity);
        return All("m", Seq(Mathbb, Grp(X("N"))), Imp(arityBound, Parens(fieldScope)));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A symmetric four-linear algebra over the three-element field has no evolution embedding.",
        H("A four-ary obstruction to evolution embeddings"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Module + ".claim"), H("The unrestricted embedding claim"),
                StatementSource.FromAuthor(Disp(Eq(Name("claim"), Parens(ClaimBody())))),
                AssessedProvenance.FromLiterature(Cfv),
                Blocks(Paragraph(DefinitionDsl.Text(
                    "Question 4.7 of Costoya, Fernández Ouaridi and Viruel asks whether every finite-dimensional "
                    + "commutative m-ary algebra embeds into an m-ary evolution algebra. The first interrogative "
                    + "of Survey Question 43 repeats this. Product(K, m, V) denotes a K-multilinear map from m "
                    + "copies of V to V. Commutativity means invariance under every permutation of the input slots. "
                    + "The target has a Hamel basis whose mixed basis tuples vanish, and the same-field linear "
                    + "embedding preserves every product. The displayed claim uses Type 1 for the target carrier and Type 2 "
                    + "for its Hamel basis index. The counterexample works at every independently chosen pair of target and basis-index universe levels."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"), H("The characteristic-three counterexample"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Parens(ClaimBody())))),
                AssessedProvenance.FromRepo(Cfv, Survey),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "Take m = 4 and the source with coordinate vectors e₀ and e₁ over the three-element field. "
                        + "Sum the four terms that take coordinate 1 from exactly one slot and coordinate 0 from the "
                        + "other three, all with output along e₀. Permuting the slots permutes the summands. "
                        + "The product on (e₀, e₀, e₀, e₁) is e₀, and the product on (e₀, e₁, e₁, e₁) is zero.")),
                    Paragraph(DefinitionDsl.Text(
                        "Every natural-basis target over this field satisfies ν(x, x, x, y) = ν(x, y, y, y). "
                        + "Expand over the finite union of the Hamel coordinate supports of x and y. "
                        + "Mixed tuples vanish. At each remaining index, the coefficients agree by a³b = ab³, "
                        + "since cubing fixes each scalar. This is the Frobenius exchange condition at q = 3 and t = 4 "
                        + "in Hugues Randriambololona, On products and powers of linear codes under componentwise "
                        + "multiplication, Appendix A, §A.5 (https://arxiv.org/html/1312.0022v3#Ax1.entry5). "
                        + "Multiplicativity would send the unequal source values to the same target value, "
                        + "contradicting injectivity.")),
                    Paragraph(DefinitionDsl.Text(
                        "The narrower expectation for characteristic zero or characteristic p > m remains outside "
                        + "this result, as does the second interrogative of Survey Question 43 on graphs, automorphism "
                        + "group schemes and universality."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Problem), ResolutionKind.Refuted)))));
}
