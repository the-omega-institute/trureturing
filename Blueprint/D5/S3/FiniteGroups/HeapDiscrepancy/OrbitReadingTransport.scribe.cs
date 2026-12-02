using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class OrbitReadingTransportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/OrbitReadingTransport";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which point on a translation orbit has the same value in a second reading?",
        H("Transport between equivariant orbit readings"),
        Blocks(
            Paragraph(Text("Consider coordinates that change by right multiplication whenever a point is translated. " +
                "Moving the point can preserve its numerical value while changing the coordinate used to read it.")),
            Describe.Lean(DescribeId.Create("orbit-transfer-reads"),
                DeclarationHandle.Create(Module + ".transfer_reads"),
                H("Matching the two readings"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write the group product multiplicatively and denote translation by x·a. Changing from f " +
                    "to g moves x by g(x)⁻¹f(x). Reading the new point by g gives f(x), by target " +
                    "equivariance and cancellation. The source reading can be arbitrary. On the regular " +
                    "action of a two-element group, a constant target reading cannot recover a source value " +
                    "outside its image.")))),
            Describe.Lean(DescribeId.Create("orbit-transfer-unique"),
                DeclarationHandle.Create(Module + ".transfer_unique"),
                H("Recovering the unique displacement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each a, both g(x·a) = f(x) and x·a = T(f,g)(x) are equivalent to a = g(x)⁻¹f(x). " +
                    "Applying g and cancelling on the left recovers a itself. These two conclusions need only " +
                    "target equivariance. Even a translation operation without a composition law satisfies " +
                    "the criterion whenever it supports such a reading.")))),
            Describe.Lean(DescribeId.Create("orbit-transfer-comp"),
                DeclarationHandle.Create(Module + ".transfer_comp"),
                H("Composing changes of readings"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If translations compose, T(g,h) after T(f,g) equals T(f,h). Both points belong to the " +
                    "same orbit and give the same h-reading. The uniqueness criterion then identifies them. " +
                    "This argument requires equivariance of g and h and permits an arbitrary f.")))),
            Describe.Lean(DescribeId.Create("orbit-transfer-equivariant"),
                DeclarationHandle.Create(Module + ".transfer_equivariant"),
                H("Transporting a translated point"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When f and g are both equivariant, translating by a commutes with changing readings. " +
                    "Translating the starting point conjugates the displacement by a. For ordinary " +
                    "permutations the factor order matters. On the regular action of S₃ the reverse order " +
                    "fails on 648 of the 1,296 tested choices of three labels and a point.")))),
            Describe.Lean(DescribeId.Create("orbit-transfer-reverse"),
                DeclarationHandle.Create(Module + ".transfer_reverse"),
                H("The exact endpoint of a round trip"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Changing from f to g and back returns x·e for any associative translation operation. It " +
                    "returns x precisely when e fixes x. In a unital action the two transports are mutual " +
                    "inverses, and restriction at any prescribed value bijects the two reading fibers. For " +
                    "the trivial group acting by a constant map on two points, translations compose and the " +
                    "constant reading is equivariant. The round trip from the other point ends at the " +
                    "constant image.")))),
            Paragraph(Text("In the square-divisible modular carry comparison, shift the two projection " +
                "coordinates together. After normalizing the common unit increment, both obstruction " +
                "readings are equivariant. Transport pairs every pair of corresponding fibers before " +
                "counting. The full Smith-form classification is given in the book’s written proof. " +
                "[Carry calculation and mod-nine census](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7254370561) " +
                "[Noncommutative replay](https://github.com/the-omega-institute/trureturing/issues/35879#issuecomment-7254522884) " +
                "[Displacement and round-trip boundaries](https://github.com/the-omega-institute/trureturing/issues/35879#issuecomment-7254603119)"))),
        []));
}
