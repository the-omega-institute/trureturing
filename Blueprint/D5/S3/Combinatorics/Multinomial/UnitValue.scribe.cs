using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Multinomial;

internal sealed class UnitValueDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unit-value criterion for natural-list multinomial coefficients.",
        H("When a multinomial coefficient equals one"),
        Blocks(
            Paragraph(Text(
                "Let l be any finite list of natural numbers. Let M(l) be its list "
                + "multinomial coefficient, counting each position separately, and let c(l) "
                + "be the length of the list obtained by removing its zero entries. "
                + "Empty lists, repeated entries and any number of zero entries are included.")),
            Describe.Lean(
                DescribeId.Create("natural-list-multinomial-unit-value"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Multinomial/UnitValue.result"),
                H("Complete unit-value criterion"),
                StatementSource.FromAuthor(Disp(new Formula.Bind(
                    FormulaQuantifier.ForAll,
                    FormulaIdentifier.Create("l"),
                    new Formula.FunctionCall(FormulaIdentifier.Create("List"),
                        [Seq(Mathbb, Sp, Grp(F.Id("N")))]),
                    Seq(F.Id("M"), Open, F.Id("l"), Close, Eq, D(1), Iff, Sp,
                        F.Id("c"), Open, F.Id("l"), Close, Leq, D(1))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The equivalence holds for every finite natural list. Removing its head "
                    + "splits the multinomial into a binomial coefficient and the tail multinomial. "
                    + "The binomial equals one exactly at its two endpoints. A positive head "
                    + "therefore requires every remaining entry to be zero, whereas a zero head "
                    + "leaves the tail criterion unchanged. Applying this result to a decimal "
                    + "digit list gives Stefano Spezia's unit-value criterion in OEIS A384955, "
                    + "revision 23 of June 15, 2025. This does not classify fixed points of the "
                    + "digit-multinomial function."))),
                DescribeRole.Theorem))));
}
