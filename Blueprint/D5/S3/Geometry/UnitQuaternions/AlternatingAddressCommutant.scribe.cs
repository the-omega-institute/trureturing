using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class AlternatingAddressCommutantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four corner labels and two marked copies on one eight-address register.",
        H("Even relabellings determine the full commutant"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("even-corner-address-commutant"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/AlternatingAddressCommutant.alternating_commutes_iff"),
                H("One-register invariance under even permutations"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    Call("CommutesWithEvenRelabellings", F.Id("A")),
                    FormulaLogicOperator.Iff, Call("CommutesWithAllRelabellings", F.Id("A"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An address consists of a copy index and one of four corners. "
                    + "Each permutation relabels the corners in both copies and preserves the index. "
                    + "For a rational matrix A on the eight addresses, commuting with all even "
                    + "relabellings is equivalent to commuting with all 24 relabellings.")),
                    Paragraph(Text("A matrix entry involves at most two distinct corners. Given an odd "
                        + "permutation, exchange two unused corners before applying it. The resulting "
                        + "even permutation agrees on both corners of the chosen entry. Thus invariance "
                        + "under even permutations determines every entry after any relabelling. "
                        + "The reverse implication follows by restricting to even permutations."))),
                DescribeRole.Theorem))));
}
