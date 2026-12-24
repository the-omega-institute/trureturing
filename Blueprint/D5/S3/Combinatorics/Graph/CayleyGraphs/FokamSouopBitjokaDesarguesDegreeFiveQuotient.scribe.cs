using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class FokamSouopBitjokaDesarguesDegreeFiveQuotientDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveQuotient.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/fokamsouopbitjoka2026deficiency");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The common-neighbor conditions of a contracted Desargues copy are impossible in the order-fifteen quotient.",
        H("The order-fifteen quotient obstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("desargues-degree-five-contraction"),
                DeclarationHandle.Create(Prefix + "no_contracted_copy"), H("No contracted copy"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let T consist of four distinct signed steps a, −a, b, −b generating the cyclic group "
                        + "of order fifteen. Map the vertices of the two Kneser sheets to that group with at most two "
                        + "vertices per fiber. Assign each full fiber a distinct cross-sheet edge whose endpoints "
                        + "are its occupants. Different assigned edges have no cross-adjacencies. The four quotient "
                        + "neighbors of each full fiber are single fibers, with occupants exactly the external neighbors "
                        + "of its assigned endpoints. Each single fiber has at most three full neighbors. These "
                        + "conditions imply a contradiction.")),
                    Paragraph(Text("He, Theorem 2, Section 3.1 (DOI 10.5281/zenodo.24765786), uses the same "
                        + "quotient and difference multiplicities. For the five-edge case with even counts, "
                        + "He rules out a four-cycle among the mixed-step neighbors. The proof here uses "
                        + "a difference of two mixed steps with odd multiplicity. For six full fibers, He "
                        + "uses closure under mixed steps and the proof here uses parity modulo three.")),
                    Paragraph(Text("The twenty vertices require at least five full fibers. Disjoint events of twenty "
                        + "among the 120 permutations of the five points bound a compatible matching by six edges. "
                        + "For five edges, the missing left pairs form a five-cycle or a triangle with two leaves at one vertex. "
                        + "Checking pairs of eligible edges in these two forms gives the sheet counts. A common "
                        + "quotient neighbor has one occupant, so its contribution can be counted on that occupant’s "
                        + "sheet. For five full fibers either every pair has one common neighbor or every pair has "
                        + "an even count and one full fiber has count two with all four others.")),
                    Paragraph(Text("For distinct quotient vertices, an odd count occurs exactly at one of the steps "
                        + "±2a or ±2b. In the first five-fiber case the full fibers are therefore closed under all "
                        + "doubled steps, which generate the entire quotient. In the even case the four neighbors "
                        + "of the distinguished full fiber in the common-neighbor count come from offsets "
                        + "±(a+b) and ±(a−b). The two positive offsets differ by 2b, producing an odd count.")),
                    Paragraph(Text("Six full fibers leave eight single fibers and one empty fiber. Each full fiber "
                        + "sends four incidences to singles, so all eight singles attain their bound of three. After "
                        + "translating the empty fiber to zero, the three residue balance equations modulo three force "
                        + "both step pairs to survive reduction and the full fibers to occupy the residue classes "
                        + "in counts 0, 3, 3. The four steps are exactly the non-full vertices in the two nonzero "
                        + "residue classes. The quotient vertices 0 and 3 then have exactly one common neighbor. "
                        + "The involution sending a common neighbor z to 3−z has no fixed point in those classes."))),
                DescribeRole.Theorem))));
}
