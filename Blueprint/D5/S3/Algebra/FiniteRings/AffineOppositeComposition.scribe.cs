using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings;

internal sealed class AffineOppositeCompositionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/FiniteRings/AffineOppositeComposition.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Classify ordered pairs of affine maps of the scalar line with both compositions prescribed.",
        H("Opposite Compositions of Affine Line Maps"),
        Blocks(
            Entry("affine-opposite-map", "affine", "An affine line map",
                "Over a commutative ring, the affine map with multiplier a and translation b sends x to ax + b. A zero multiplier gives a constant map.",
                DescribeRole.Definition),
            Entry("affine-opposite-coordinates", "coordinates", "Coordinates of every affine map",
                "The affine self-maps of the scalar line are in bijection with coefficient pairs. Evaluation at zero gives the translation. Subtracting it from the value at one gives the multiplier.",
                DescribeRole.Definition),
            Entry("affine-opposite-fiber", "Fiber", "The simultaneous composition fiber",
                "An element is an ordered pair (A,B) of affine self-maps such that B after A is P and A after B is Q.",
                DescribeRole.Definition),
            Entry("affine-opposite-parameters", "Parameters", "The remaining three coefficients",
                "Write P=(a,b), Q=(a',d), A=(u,v), and B=(s,t). The three retained coefficients u,v,s satisfy a'=a, us=a and d=ub+(1-a)v.",
                DescribeRole.Definition),
            Entry("affine-opposite-parametrization", "fiberEquivParameters", "Parametrization by elimination",
                "Over a commutative ring, the simultaneous composition fiber is equivalent to the three-coefficient parameter set. The inverse constructs the second translation as t=b-sv.",
                DescribeRole.Definition),
            Theorem("affine-opposite-realizability", "fiber_nonempty_iff", "Exact compatibility over a field",
                "The fiber is inhabited exactly when a'=a and, if a=1, the translations b and d are either both zero or both nonzero.",
                "For a different from one, choose a multiplier pair with product a and solve for v by dividing by 1-a. When a=1 the first multiplier must be nonzero and d=ub. For nonzero b and d choose u=d/b; for two zero translations any nonzero u works."),
            Theorem("affine-opposite-count", "card_fiber", "Cardinality over a finite field",
                "For a finite field of size q, incompatible data have count zero. With equal multipliers, the count is 2q-1 at a=0, q-1 at a different from zero and one, q(q-1) at a=1 with both translations zero, and q at a=1 with both translations nonzero.",
                "If a differs from one, each multiplier pair has unique translations. For product zero, split the pairs into u=0 with arbitrary s, and nonzero u with s=0. For nonzero product choose a unit u and solve for s. At a=1 the translation v is free, and the multiplier u is free among units in the zero-translation case and fixed in the nonzero-translation case."))));

    private static DocumentBlock Entry(string id, string name, string title, string statement, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), role);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
