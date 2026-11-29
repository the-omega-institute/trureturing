using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class TernaryOddFieldEnvelopeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/TernaryOddFieldEnvelope";
    private const string Problem = "costoya-fernandez-ouaridi-viruel-2026-ternary-envelope-odd-field";
    private static readonly LibraryNoteRef Cfv =
        LibraryNoteRef.Create("D5/L/QuadraticForms/costoya2026commutative");
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Apply(Formula map, params Formula[] args) => new Formula.Apply(map, [.. args]);

    private static Formula CurriedProduct(Formula field, Formula space) =>
        Call("LinearMap", field, space, Call("LinearMap", field, space, space));

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula All(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, type, body);

    private static Formula Some(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.Exists, name, type, body);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula Statement()
    {
        var k = F.Id("K");
        var v = F.Id("V");
        var x = F.Id("x");
        var y = F.Id("y");
        var i = F.Id("i");
        var j = F.Id("j");
        var mu = F.Id("mu");
        var nu = F.Id("nu");
        var f = F.Id("f");
        var finFive = Call("Fin", D(5));
        var target = new Formula.TypeArrow(finFive, k);
        var basis = Call("CoordinateBasis", k, finFive);

        var commutes = All("x", v, All("y", v, Eq(Apply(mu, x, y), Apply(mu, y, x))));
        var naturalBasis = All("i", finFive, All("j", finFive,
            Imp(Ne(i, j), Eq(Apply(nu, Apply(basis, i), Apply(basis, j)), D(0)))));
        var multiplicative = All("x", v, All("y", v,
            Eq(Apply(f, Apply(mu, x, y)), Apply(nu, Apply(f, x), Apply(f, y)))));
        var conclusions = And(Eq(Call("finrank", k, target), D(5)),
            And(Call("IsEvolutionAlgebra", nu), And(Seq(Open, naturalBasis, Close),
                And(Call("Injective", f), And(Seq(Open, multiplicative, Close),
                    Le(Call("ProductSpan", nu), Call("Range", f)))))));
        var envelope = Some("nu", CurriedProduct(k, target),
            Some("f", Call("LinearMap", k, v, target), conclusions));
        var hypotheses = And(Ne(Call("Cast", k, D(2)), D(0)),
            And(Le(D(4), Call("Cardinal", k)),
                And(Eq(Call("finrank", k, v), D(3)), Seq(Open, commutes, Close))));
        return All("K", F.Id("Field"), All("V", Call("Module", k),
            All("mu", CurriedProduct(k, v), Imp(Seq(Open, hypotheses, Close), envelope))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every commutative ternary product over a field with two nonzero and at least four elements has a five-dimensional evolution envelope.",
        H("Five-dimensional evolution envelopes for ternary products"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("five-dimensional-envelope"),
                DeclarationHandle.Create(Module + ".five_dimensional_envelope"),
                H("The five-dimensional upper bound"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Cfv, Survey),
                Blocks(
                    Paragraph(Text("Let K be a field in which two is nonzero and whose cardinality is at least four. "
                        + "For every commutative bilinear product mu on a three-dimensional K-vector space V, "
                        + "there is an evolution product nu on the space of five coordinates over K. "
                        + "Its coordinate vectors form a natural basis, so different coordinate vectors multiply to zero. "
                        + "There is an injective K-linear map f preserving every pair product. "
                        + "The linear span of all products for nu lies inside the range of f. The hypotheses allow degenerate products.")),
                    Paragraph(Text("The six unordered coefficient slots map to the corresponding source basis products. "
                        + "A kernel of dimension at least three provides independent quadrics on the dual space. "
                        + "A polar determinant furnishes a point where two polar covectors are independent. "
                        + "A linear combination gives a quadric with a smooth isotropic point. "
                        + "After splitting a hyperbolic pair, evaluation at three distinct nonzero scalars shows that "
                        + "every quadric vanishing on its isotropic covectors is proportional to that quadric.")),
                    Paragraph(Text("The six-coordinate profiles of the isotropic covectors therefore span the five-dimensional "
                        + "annihilator of the quadric. Choose a basis of five profiles and expand each row of the source "
                        + "multiplication in that basis. The five corresponding covectors still separate source vectors. "
                        + "They give the embedding coordinates. The row expansions determine the five target basis squares "
                        + "inside the image and give multiplicativity by bilinearity."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Problem), ResolutionKind.Proved)),
            Paragraph(Text("The field F3 lies outside the cardinality hypothesis. Multiplication of F27 over F3 attains "
                + "evolution embedding dimension six by the Winograd and de Groote bilinear-rank bound "
                + "as stated by Ballet, Pieltant, Rambaud and Sijsling in Section 1.2, together with "
                + "Costoya, Fernández Ouaridi and Viruel, Theorem 3.5. From an evolution embedding, the target natural "
                + "basis gives a bilinear algorithm with at most one term per coordinate by applying a linear left "
                + "inverse to the basis squares. This boundary is cited from the literature."))), []));
}
