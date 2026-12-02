using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Periodic;

internal sealed class EulerTangentValuationDocument : IScribeDocumentDefinition
{
    private const string Theorem =
        "D5/S1/Recurrence/Periodic/EulerTangentValuation.tangent_valuation_exact";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The odd ordinary Euler up-down numbers have an exact dyadic valuation.",
        H("The dyadic valuation of the odd Euler up-down numbers"),
        Blocks(
            Paragraph(Text("E denotes the ordinary Euler up-down sequence A000111 with E(0)=1. "
                + "At index k=2n-1 it equals the tangent number T(n) of Brent and Harvey, "
                + "Fast Computation of Bernoulli, Tangent and Secant Numbers, §2 and equation (14), "
                + "arXiv:1108.0286v3.")),
            Describe.Lean(
                DescribeId.Create("eulertangentvaluation-tangent-valuation-exact"),
                DeclarationHandle.Create(Theorem), H("The exact valuation at every odd index"),
                StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Rescale the Bernoulli generating series at 2X and 4X "
                    + "and subtract. The coefficient at k+1 gives the signed tangent coefficient "
                    + "times k+1 as a product of the Bernoulli number of index k+1, a power of two, "
                    + "and an odd factor. The Bernoulli number has valuation minus one because "
                    + "k+1 is positive and even. The sign preserves the valuation, so the sum "
                    + "of the valuations of E(k) and k+1 equals k. At k=1 the valuation is zero."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var k = F.Id("k");
        var successor = new Formula.Binary(k, FormulaBinaryOperator.Add, D(1));
        var difference = new Formula.Binary(k, FormulaBinaryOperator.Subtract, Valuation(successor));
        return Seq(Forall, Sp, k, Colon, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
            Call("Odd", k), Sp, Implies, Sp, Valuation(Call("E", k)), Sp, Eq, Sp, difference);
    }

    private static Formula Valuation(Formula argument) =>
        new Formula.Apply(new Formula.Subscript(F.Id("v"), D(2)), [argument]);

    private static Formula Call(string name, Formula argument) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [argument]);
}
