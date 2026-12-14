using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class FixedStateFourObservableSpecialCasesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dimension four and the attained four-observable ranges at scalar and rank-one density states.",
        H("Fixed-State Four-Observable Special Cases"),
        Blocks(
            Result("quotient-dimension-four-iff", "quotient_dimension_four_iff",
                "The four-dimensional quotient",
                new Formula.Logic(Seq(Call("D", Rho), Eq, F.D(4)), FormulaLogicOperator.Iff,
                    new Formula.Logic(Seq(Call("rank", Rho), Eq, F.D(1)), FormulaLogicOperator.And,
                        Seq(F.Id("d"), Eq, F.D(3)))),
                "The real covariance quotient has dimension four exactly when the density "
                + "matrix has rank one and its size is three. With rank r and size d, "
                + "dimension four gives r(2d−r)=5 and r≤d. These imply r≤2, and rank two "
                + "would make the product even."),
            Result("maximally-mixed-four-observable-range", "maximally_mixed_four_observable_range",
                "The maximally mixed range",
                Seq(Call("ratios", Rho), Eq, Call("scalarStateRange", F.Id("d"))),
                "For the density matrix I/d, the attainable ratio set is empty for d below "
                + "three and is the singleton {0} for d at least three. All live pairs "
                + "have zero speed, and the quotient dimension is d²−1."),
            Result("pure-four-observable-range", "pure_four_observable_range",
                "The pure-state range",
                Seq(Call("ratios", Rho), Eq, Call("pureStateRange", F.Id("d"))),
                "For a density matrix of rank one, the attainable ratio set is empty for "
                + "d below three, is {1} for d equal to three, and is [0,1] for d above "
                + "three. Each live pair connects the unique positive eigenvalue to a "
                + "zero eigenvalue and has speed one. The quotient dimension is 2d−2."))));

    private static DocumentBlock.Describe Result(string id, string name, string heading, Formula formula,
        string explanation) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
        StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
