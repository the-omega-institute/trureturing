using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability;

internal sealed class ExactCheckCapacityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three fixed half-duplex data rounds with exact checks have sharp capacity ten.",
        H("The size of a three-round fooling family"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("capacity"),
                DeclarationHandle.Create("D5/S0/Computability/ExactCheckCapacity.capacity"),
                H("Exactly the finite label sets of size at most ten"),
                StatementSource.FromAuthor(Capacity()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Each label determines a row of three simultaneous actions. "
                        + "Every listener checks a fixed expected bit. Two further directed "
                        + "rounds exchange the local pass bits. Both outputs must be "
                        + "independent of the adversary on every ordered input pair. "
                        + "The diagonal accepts, and each distinct pair has a rejecting order.")),
                    Paragraph(Text(
                        "Group the eight letters at the first position in five ways. "
                        + "One group consists of all double sends. For each ordered bit pair "
                        + "take the double send together with the two one-way transmissions "
                        + "carrying the corresponding bits. Each letter belongs to two groups. "
                        + "Inside a group no initial mismatch is possible in either direction. "
                        + "Deleting that position therefore preserves compatibility and distinctness.")),
                    Paragraph(Text(
                        "Counting the memberships gives at most two labels in one round "
                        + "and five in two rounds. Eleven three-round labels would give at "
                        + "least twenty-two memberships. At most five belong to the double-send "
                        + "group. One of the four other groups must therefore contain five labels.")),
                    Paragraph(Text(
                        "Complementing bits in either direction and exchanging the players "
                        + "globally normalizes that group. For its two-letter tails, two "
                        + "groups cover at most four rows. Complementary choices of the "
                        + "groups force two different initial double sends. At least one "
                        + "of these rows ends with a listener. Move it to 04 and test "
                        + "the compatible triples of common neighbours with a second row. "
                        + "The normalized tails are 04, 25, 42, 50 and 77.")),
                    Paragraph(Text(
                        "If all outside rows project to pairwise compatible tails, there are "
                        + "at most five. Otherwise a pair with incompatible tails needs a "
                        + "mismatch in the first position. Up to order the only possible first "
                        + "letters for such a pair are (1,5) and (2,7). Each normalized tail "
                        + "must admit a first letter making its row compatible with both rows "
                        + "of the pair. This test excludes (1,5) for incompatible tails. "
                        + "For (2,7) the remaining rows cannot start with 2 and have at most "
                        + "three possible tails. They now project injectively to compatible "
                        + "tails, so at most three more rows can join the pair.")),
                    Paragraph(Text(
                        "For the converse, form both extensions of each normalized two-letter "
                        + "word by appending 4 and 5 separately. All ninety ordered pairs of "
                        + "distinct indices pass the compatibility tests. This forces distinctness "
                        + "and gives a valid protocol. Restrict the ten-label family along "
                        + "any injection of the given labels. This also covers the empty set."))),
                DescribeRole.Theorem))));

    private static Formula Capacity()
    {
        var labels = F.Id("I");
        var type = Seq(Operatorname, Grp(F.Id("Type")));
        var protocol = new Formula.Apply(F.Id("Protocol"), [labels, D(3)]);
        var valid = new Formula.Apply(F.Id("Valid"), [F.Id("p")]);
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("p"),
            protocol, valid);
        var bound = new Formula.Relation(new Formula.Apply(F.Id("card"), [labels]),
            FormulaRelationOperator.LessThanOrEqual, D(1, 0));
        var result = new Formula.Logic(Seq(Open, exists, Close), FormulaLogicOperator.Iff, bound);
        var finite = Seq(OpenBracket, new Formula.Apply(F.Id("Fintype"), [labels]),
            CloseBracket, Sp, result);
        return Disp(new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("I"), type, finite));
    }
}
