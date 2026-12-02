using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Poisson;

internal sealed class PaisPoissonEvenIsomorphismDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Poisson/PaisPoissonEvenIsomorphism";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LieTheory/gahramanovmammadov2026pais");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "The even-exponent sign substitutions give Poisson isomorphisms of the resonant real quotient.",
            "unbounded-symbolic-proof"),
        H("Even-exponent Poisson isomorphism"),
        Blocks(
            Paragraph(Text(
                "Let u, v, x and y be the classes of H₁, H₂, X and Y in the real polynomial quotient "
                + "Paper(n,m) with relation x²+y²=uⁿvᵐ. Gahramanov and Mammadov give two sign "
                + "substitutions in Section 5.3, equations (28) and (29). Use the quotient bracket "
                + "of sign s=−1 for the alternative structure and s=1 for the canonical structure. "
                + "The displayed bracket leaves the proofs of positivity implicit.")),
            Describe.Lean(DescribeId.Create("pais-poisson-even-isomorphism-result"),
                DeclarationHandle.Create(Module + ".result"), H("Isomorphism when an exponent is even"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Write the substitution as u ↦ au, v ↦ −av, x ↦ x and y ↦ ay. "
                        + "Use a=1 when m is even and a=−1 when n is even. In both cases a²=1 and "
                        + "aⁿ(−a)ᵐ=1. The polynomial map into the quotient therefore sends the "
                        + "defining relation to zero, so it descends through the principal ideal. "
                        + "Its square fixes each generator and is the identity by quotient and "
                        + "polynomial extensionality.")),
                    Paragraph(Text(
                        "For the pairs (u,v), (u,x), (v,x), (u,y), (v,y) the transported "
                        + "bracket values on the alternative generators are respectively "
                        + "0, Ωay, −Ωay, −Ωx, Ωx, which agree with the canonical bracket on "
                        + "their images. For (x,y), positivity gives "
                        + "aⁿ⁻¹(−a)ᵐ⁻¹=−1. The linear factor nv−mu on the alternative side "
                        + "becomes −a(nv+mu), so their product contributes the factor a. "
                        + "The canonical bracket on x and ay has the same factor.")),
                    Paragraph(Text(
                        "Skew symmetry and the vanishing diagonal give the whole generator "
                        + "table. Conjugate the canonical bracket through the inverse algebra "
                        + "equivalence and compare it with the alternative bracket. Each "
                        + "Hamiltonian pulls back along the quotient projection to a derivation "
                        + "on the polynomial ring with values in the quotient. Polynomial "
                        + "derivation extensionality and surjectivity extend the comparison in "
                        + "the second argument, and skew symmetry lets the same argument "
                        + "extend it in the first. The construction is uniform in every real "
                        + "frequency Ω, including Ω=0."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula ExistsF(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Paper() => Call("Paper", F.Id("n"), F.Id("m"));
    private static Formula Ham(Formula s, Formula f, Formula g) => Call("ham",
        Call("bracket", Call("paperPoisson", F.Id("n"), F.Id("m"), F.Id("omega"), s)), f, g);
    private static Formula Image(Formula f) => new Formula.Apply(F.Id("e"), [f]);

    private static Formula Statement()
    {
        var n = F.Id("n");
        var m = F.Id("m");
        var f = F.Id("f");
        var g = F.Id("g");
        var nat = new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
        var real = new Formula.NamedConstant(FormulaIdentifier.Create("Real"));
        var positive = new Formula.Logic(new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n),
            FormulaLogicOperator.And, new Formula.Relation(D(0), FormulaRelationOperator.LessThan, m));
        var parity = new Formula.Logic(Call("Even", n), FormulaLogicOperator.Or, Call("Even", m));
        var hypotheses = new Formula.Logic(positive, FormulaLogicOperator.And, parity);
        var equality = new Formula.Relation(Image(Ham(Seq(Minus, D(1)), f, g)),
            FormulaRelationOperator.Equal, Ham(D(1), Image(f), Image(g)));
        var preserve = All("f", Paper(), All("g", Paper(), equality));
        var conclusion = ExistsF("e", Call("AlgEquiv", real, Paper(), Paper()), preserve);
        return All("n", nat, All("m", nat,
            new Formula.Logic(hypotheses, FormulaLogicOperator.Implies, All("omega", real, conclusion))));
    }
}
