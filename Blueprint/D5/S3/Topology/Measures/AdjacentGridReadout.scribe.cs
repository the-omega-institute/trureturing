using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class AdjacentGridReadoutDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Topology/Measures/AdjacentGridReadout.";

    private static Formula ForAll(string variable, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(variable), domain, body);

    private static Formula Statement()
    {
        var f = Id("f");
        var c = Id("C");
        var j = Id("j");
        Formula At(Formula index) => new Formula.Apply(f, [index]);
        var second = Subtract(Subtract(At(Add(j, Num(1))), At(j)), Subtract(At(j), At(Subtract(j, Num(1)))));
        var local = new Formula.Relation(new Formula.Absolute(second), FormulaRelationOperator.LessThanOrEqual,
            Multiply(Num(2), c));
        return ForAll("f", new Formula.TypeArrow(Id("Z"), Id("Cplx")), ForAll("C", Id("R"),
            new Formula.Logic(Call("AdjacentBound", f, c), FormulaLogicOperator.Iff, ForAll("j", Id("Z"), local))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A local difference test determines the sharp replacement bound for a complex observable on the integer grid.",
        H("Complex readout error under an adjacent mean-matched replacement"),
        Blocks(
            Describe.Lean(DescribeId.Create("adjacent-bound"), DeclarationHandle.Create(Prefix + "AdjacentBound"),
                H("Uniform replacement error"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose an integer lower site k and a finite list of integer relative sites s. " +
                    "The nonnegative weights sum to one and their weighted mean relative site is t in [0,1]. " +
                    "Compare the complex weighted readout at k+s with weights 1-t and t at k and k+1. " +
                    "The magnitude of their difference must be at most C times the weighted mean of s(s-1)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("difference-test"),
                DeclarationHandle.Create(Prefix + "adjacentBound_iff_second_difference"),
                H("A sharp centered second-difference test"), StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Subtract the complex affine function interpolating the readout at k and k+1. " +
                        "Forward induction controls both the first-difference drift and the residual. " +
                        "At the nth step their bounds are 2nC and n(n-1)C. " +
                        "Running the same induction backward from k+1 establishes the residual bound on the left.")),
                    Paragraph(Text("The two laws have the same mass and mean, so their affine contributions agree. " +
                        "The triangle inequality averages the residual bounds with the nonnegative weights. " +
                        "For the reverse implication, place half the mass on each neighbor of an arbitrary site j. " +
                        "The neighboring mixture has quadratic excess one. Its adjacent comparison is concentrated at j, " +
                        "so the error is half the magnitude of the centered second difference.")),
                    Paragraph(Text("For the phase readout exp(i theta m), factoring out the central unit phase leaves " +
                        "2 cos(theta) - 2. The sharp coefficient is therefore 1 - cos(theta). " +
                        "This phase computation applies the formally proved general criterion."))), DescribeRole.Theorem))));
}
