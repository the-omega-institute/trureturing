using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.YangQubitHellinger;

internal sealed class PureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var identity = D(1);
        var rho = Call("rankOneDensity", x);
        var sigma = Call("rankOneDensity", y);
        var difference = Subtract(rho, sigma);
        var centered = Subtract(Add(rho, sigma), identity);
        var eps = Subtract(D(1), Call("re", Trace(Multiply(rho, sigma))));
        var laws = And(Equal(Trace(difference), D(0)), And(Equal(Trace(centered), D(0)),
            And(Equal(Multiply(difference, difference), Call("smul", Call("ofReal", eps), identity)),
                And(Equal(Multiply(centered, centered),
                        Call("smul", Call("ofReal", Subtract(D(1), eps)), identity)),
                    Equal(Multiply(difference, centered), Call("neg", Multiply(centered, difference)))))));
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var vectors = new Formula.TypeArrow(Call("Fin", D(2)), complex);
        var statement = All("x", vectors, All("y", vectors, Implies(Unit(x), Implies(Unit(y), laws))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Derive the squared and mixed products of two pure-state qubit coordinates.",
            H("Algebra of a pure-state qubit pair"),
            Blocks(Describe.Lean(DescribeId.Create("pure-qubit-pair-algebra"),
                DeclarationHandle.Create("D5/S3/QuantumBounds/Designs/YangQubitHellinger/Pure.qubit_state_algebra"),
                H("Traces, squares, and anticommutation"), StatementSource.FromAuthor(Disp(statement)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The density of a ket is its outer product with its conjugate. For unit kets these densities are idempotent with trace one. The trace overlap is the squared norm of their inner product, hence real and between zero and one by the two-coordinate Lagrange identity.")),
                    Paragraph(Text("The difference and the centered sum have trace zero. QubitWeightedCommutator.traceless_square gives each square as half its trace times the identity. The trace equalities identify those coefficients as the infidelity and one minus the infidelity, respectively. In the sum of the two mixed products, idempotence cancels both squared densities against the terms involving the identity."))),
                DescribeRole.Theorem))));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Trace(Formula x) => Call("trace", x);
    private static Formula Unit(Formula x) => Equal(Call("dotProduct", Call("star", x), x), D(1));
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Implies(Formula premise, Formula body) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, body);
}
