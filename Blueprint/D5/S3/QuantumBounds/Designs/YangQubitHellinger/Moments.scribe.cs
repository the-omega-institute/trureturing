using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.YangQubitHellinger;

internal sealed class MomentsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/YangQubitHellinger/Moments.";

    public DocumentDefinition Create()
    {
        var x = F.Id("X");
        var y = F.Id("Y");
        var identity = D(1);
        var xx = Trace(Multiply(x, x));
        var yy = Trace(Multiply(y, y));
        var xy = Trace(Multiply(x, y));
        var mixed = Add(Multiply(xx, yy), Multiply(D(2), new Formula.Power(xy, D(2))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Evaluate four traceless qubit contractions against the normalized symmetric projector.",
            H("Traceless qubit contractions of the fourth tensor moment"),
            Blocks(
                Paragraph(Text("Each contraction is the trace of the four-factor tensor product multiplied by the four-factor symmetric projector divided by five. Rewrite its entries using the permutation count and sum over the four binary positions. A traceless matrix has its bottom-right entry equal to the negative of its top-left entry. Substituting those entries and collecting monomials yields the formulas below. The pure fourth contraction also follows by substituting Y equal to X in the mixed fourth contraction.")),
                Theorem("second", "contract_second", "Second contraction",
                    OverX(Equal(Call("contract", x, x, identity, identity), new Formula.Fraction(xx, D(6))))),
                Theorem("third", "contract_third", "Third contraction",
                    OverXY(Equal(Call("contract", x, x, y, identity), D(0)))),
                Theorem("mixed-fourth", "contract_mixed_fourth", "Mixed fourth contraction",
                    OverXY(Equal(Call("contract", x, x, y, y), new Formula.Fraction(mixed, D(6, 0))))),
                Theorem("pure-fourth", "contract_fourth", "Pure fourth contraction",
                    OverX(Equal(Call("contract", x, x, x, x),
                        new Formula.Fraction(new Formula.Power(xx, D(2)), D(2, 0))))))));
    }

    private static DocumentBlock Theorem(string id, string name, string title, Formula statement) =>
        Describe.Lean(DescribeId.Create(id + "-qubit-contraction"), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(id switch
            {
                "second" => "The identity factors leave the trace of the square divided by six.",
                "third" => "The terms cancel after the two trace-zero substitutions.",
                "mixed-fourth" => "The surviving pairings give one product of traces of squares and twice the square of the mixed trace.",
                _ => "Identifying the two matrices in the mixed formula gives three equal terms divided by sixty."
            }))),
            DescribeRole.Theorem);

    private static Formula Trace(Formula x) => Call("trace", x);

    private static Formula OverX(Formula body) => Traceless("X", body);

    private static Formula OverXY(Formula body) => Traceless("X", Traceless("Y", body));

    private static Formula Traceless(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), Call("QubitMatrix"),
            new Formula.Logic(Equal(Trace(F.Id(name)), D(0)), FormulaLogicOperator.Implies, body));
}
