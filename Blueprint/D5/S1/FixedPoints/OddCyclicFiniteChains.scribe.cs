using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.FixedPoints;

internal sealed class OddCyclicFiniteChainsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Periodic states, exact periods and transient bounds for odd-sign cyclic finite chains.",
        H("Odd-Sign Cyclic Finite Chains"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("singleseam"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.SingleSeam"),
                H("One reversing edge"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The seam is indexed by its outgoing edge. Every other edge preserves the weak order."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signededges"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.SignedEdges"),
                H("Prescribed edge signs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The prescribed weak signs constrain inputs in the valid rank intervals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("odd-sign-reorientation"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.odd_sign_reorientation"),
                H("Odd sign reorientation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Toggle the prescribed sign at the chosen seam to obtain an even pattern. The even orientation then yields the site reflections. Capping each input before applying the reflections extends the resulting single-seam edge maps to all natural ranks. The reflection is involutive on valid states and intertwines the two synchronous updates in both directions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("periodicranks"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.periodicRanks"),
                H("Local periodic ranks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The alphabet at a site is the set of valid ranks fixed by the square of its full-cycle return map."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("periodic-iff-two-rounds"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.periodic_iff_two_rounds"),
                H("Periodic states and squared returns"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full return crosses the reversing seam once and is antitone. Its square is monotone, so its periodic ranks on a total order are fixed. A valid global state is periodic exactly when two full rounds fix the entire state, equivalently when each site carries one of its local periodic ranks."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("periodicalphabet"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.periodicAlphabet"),
                H("Increasing periodic labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Travel transports the local periodic sets bijectively. Increasing enumeration gives the same alphabet size at each site."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("wordtick"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.wordTick"),
                H("Rotation with seam reversal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A tick moves all letters one place forward. The letter crossing the seam is reversed in the ordered alphabet."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("periodicword"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.periodicWord"),
                H("Words of periodic ranks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The product of the local periodic sets is the type of valid periodic states. Enumerating each factor in increasing order gives one word of length k."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("periodic-word-tick"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.periodic_word_tick"),
                H("Periodic word dynamics"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonseam edge induces an increasing bijection on the common alphabet and hence acts as the identity on its labels. The seam induces the unique order-reversing bijection. The common alphabet size is positive for nonempty chains and fits inside every site."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("period-spectrum"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.period_spectrum"),
                H("Exact global least periods"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("One revolution reverses every letter and two revolutions restore the word. A period dividing k forces every letter to be the unique midpoint, which exists for odd r. For each positive divisor d of 2k that does not divide k, the periodic extension with d/2 copies of a letter followed by d/2 copies of its reversal realizes exact period d when r is at least two. The periods describe the full synchronous state. For k = 1 the nonconstant period is two, and for k = 2 it is four. In the bijective Boolean case r = 2, the period support agrees with Theorem 4 of Demongeot, Melliti, Noual, Regnault and Sené (arXiv:2204.10686v1). The even-sign companion has ordinary rotation and permits each positive divisor of k when two equilibrium labels exist."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("equilibrium-count"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.equilibrium_count"),
                H("Equilibrium count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The constant midpoint word is the unique equilibrium when r is odd. An even alphabet has no midpoint or equilibrium."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("synchronous-acceptance"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChains.synchronous_acceptance"),
                H("Upper bound for the first periodic tick"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each travelling coordinate reaches a size-m site within L ticks. Up to its first periodic rank, successive visits to that site are distinct and consume at most m minus r nonperiodic ranks. Local periodic membership propagates along each edge, so the global state is periodic by k(m minus r) plus L. A size-one chain forces r = 1, and when r = 1 the periodic restriction consists of the unique equilibrium."))),
                DescribeRole.Theorem))));
}
