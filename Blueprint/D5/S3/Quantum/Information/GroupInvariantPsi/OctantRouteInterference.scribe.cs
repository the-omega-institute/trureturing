using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GroupInvariantPsi;

internal sealed class OctantRouteInterferenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Information/GroupInvariantPsi/OctantRouteInterference.";

    private static Formula Statement()
    {
        Formula c = Id("c"), b = Id("b");
        Formula port = Call("ifThenElse", b, new Formula.Fraction(Num(225),Num(3034)),
            new Formula.Fraction(Num(1),Num(10)));
        Formula pair = Call("pair", new Formula.Fraction(Num(16),Num(25)), port);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("c"), Id("ComplexUnits"),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("b"), Id("Bool"),
                Equal(Call("readings", c, b), pair)));
    }

    private static DocumentBlock.Describe Definition(string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant()), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))),
            DescribeRole.Definition);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two rational pivots at equal height in the spherical octant yield different difference-port powers under coherent forward and reverse recombination.",
        H("Reverse-route interference at equal octant clock share"), Blocks(
            Definition("pivot", "Two rational unit directions", "The boundary direction is (4/5,0,3/5) and the interior direction is (12/25,16/25,3/5)."),
            Definition("clockShare", "Gram clock share", "Let the three matrix rows be the first coordinate direction, the pivot, and the second coordinate direction. The clock share is one minus the determinant of their Gram matrix."),
            Definition("differencePort", "Balanced difference output", "For complex amplitudes a and b, divide the squared modulus of a−b by twice the sum of their powers."),
            Definition("readings", "Coherent forward and reverse transport", "The ordered qubit projector traces around the two opposite loops are the arm amplitudes. Give each the same nonzero complex gain, matching transfer amplitude and dynamical phase."),
            Describe.Lean(DescribeId.Create("ports"), DeclarationHandle.Create(Prefix+"equal_clock_distinct_ports"),
                H("Two powers on one clock level"), StatementSource.FromAuthor(Statement()), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every common nonzero complex gain and either pivot, the clock share is 16/25. The boundary route gives power 1/10 and the interior route gives 225/3034 at the difference output.")),
                    Paragraph(Text("The endpoint coordinate directions reduce the Gram determinant to the squared third coordinate. The ordered Bloch trace identity makes the two traces conjugate, with real part (1+x+y)/4 and imaginary parts ±z/4. The common gain cancels from the normalized difference power. Substitution of the two unit directions gives the claimed fractions."))), DescribeRole.Theorem))));
}
