using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class OddOrderStarsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/OddOrderStars";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which part of a commuting-partner count can already be read from the group order?",
        H("Commuting partners in an odd-order group"),
        Blocks(
            Paragraph(Text("In a finite group, let a point return when its nth power is the identity. " +
                "Assign s ordered partners to the point, each commuting with it. The point contributes " +
                "the sth power of its centralizer size. At s = 0 it contributes one.")),
            Describe.Lean(DescribeId.Create("odd-order-centralizer-moment"),
                DeclarationHandle.Create(Module + ".centralizer_moment_mod_four"),
                H("The fourth residue of the partner count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a group of odd order, the sum is congruent modulo four to " +
                    "the number of returning points times the sth power of the group order. " +
                    "Pair each nonidentity return with its inverse. The two centralizers agree, " +
                    "and their sizes are odd by Lagrange's theorem. Replacing both contributions by " +
                    "the power of the group order changes the sum by a multiple of four. " +
                    "The identity already commutes with every element."))))),
        []));
}
