using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviSeventeenCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviSeventeenCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A joint bound on horizontal deficit and transverse spread for seventeen shifts.",
        H("The transverse occupancy bound for seventeen shifts"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-seventeen-transverse-occupancy"),
            DeclarationHandle.Create(Module + ".strict_deficit_forces_exceptional"),
            H("A strict deficit forces an exceptional fiber"),
            StatementSource.FromLean(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Each fiber has three parallel cubes with occupancies between zero and "
                    + "twenty-seven. Its residue is their sum modulo twenty-seven. Its "
                    + "spread is the maximum occupancy minus the minimum occupancy. Its "
                    + "horizontal bound is the sum of the three cube deficit bounds for "
                    + "the chosen horizontal shift count. The theorem allows any finite "
                    + "family of fibers.")),
                Paragraph(Text(
                    "For each horizontal count, a table gives a lower potential by residue "
                    + "and exact spread up to seven. The local inequalities compare the "
                    + "table with each occupancy triple. The composition inequalities "
                    + "compare an entry at the sum of two residues and spreads with the sum "
                    + "of their entries. Induction on the finite family then bounds its "
                    + "total horizontal deficit from below by the potential at its total "
                    + "residue and spread.")),
                Paragraph(Text(
                    "Apply both budgets and the strict upper threshold to the table "
                    + "entries for both signs of each residue. Only horizontal count seven, "
                    + "cyclic distance six and transverse budget four survive. A second "
                    + "seven-shift table applies when both occupancy multisets {0,3,3} and "
                    + "{24,24,27} are absent. At distance six and spread at most four "
                    + "it gives a horizontal deficit greater than twenty-four. That "
                    + "exceeds the horizontal budget, so some fiber must have one of the "
                    + "two exceptional multisets."))),
            DescribeRole.Theorem))));
}
