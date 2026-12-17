/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots1024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 1024. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1024

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 7039), (1, leaf 7144), (2, leaf 7041), (3, leaf 7145), (6, leaf 7044), (7, leaf 7146), (14, leaf 7048), (15, leaf 7049), (17, leaf 7147), (19, leaf 7148), (23, leaf 7149), (31, leaf 7055), (81, leaf 7150), (83, leaf 7151), (87, leaf 7152), (95, leaf 7058), (209, branch [(0, leaf 12058), (1, leaf 12059), (17, leaf 12060), (81, leaf 12061), (209, leaf 12062), (465, branch [(0, leaf 7269), (1, leaf 7276)]), (467, branch [(0, leaf 7269), (1, leaf 7277)]), (469, leaf 12096), (473, leaf 12097), (497, branch [(0, leaf 7269), (1, leaf 7276)]), (499, branch [(0, leaf 7269), (1, leaf 7277)])]), (211, branch [(0, leaf 12065), (1, leaf 12066), (17, leaf 12067), (81, leaf 12068), (209, leaf 12069), (465, branch [(0, leaf 7271), (1, leaf 7278)]), (467, branch [(0, leaf 7271), (1, leaf 7279)]), (469, leaf 12098), (473, leaf 12099), (497, branch [(0, leaf 7271), (1, leaf 7278)]), (499, branch [(0, leaf 7271), (1, leaf 7279)])]), (213, branch [(0, leaf 12058), (1, leaf 12100)]), (215, branch [(0, leaf 12073), (1, leaf 12101)]), (217, branch [(0, leaf 12058), (1, leaf 12102)]), (219, branch [(0, leaf 12065), (1, leaf 12103)]), (221, branch [(0, leaf 12058), (1, leaf 12100)]), (223, branch [(0, leaf 12011), (1, leaf 12104)]), (241, branch [(0, leaf 12058), (1, leaf 12059), (17, leaf 12060), (81, leaf 12061), (209, leaf 12062), (465, branch [(0, leaf 7269), (1, leaf 7276)]), (467, branch [(0, leaf 7269), (1, leaf 7273)]), (469, leaf 12096), (473, leaf 12097), (497, branch [(0, leaf 7269), (1, leaf 7276)]), (499, branch [(0, leaf 7269), (1, leaf 7273)])]), (243, branch [(0, leaf 12065), (1, leaf 12066), (17, leaf 12067), (81, leaf 12068), (209, leaf 12069), (465, branch [(0, leaf 7271), (1, leaf 7274)]), (467, branch [(0, leaf 7271), (1, leaf 7275)]), (469, leaf 12098), (473, leaf 12099), (497, branch [(0, leaf 7271), (1, leaf 7274)]), (499, branch [(0, leaf 7271), (1, leaf 7275)])]), (245, branch [(0, leaf 12058), (1, leaf 12100)]), (247, branch [(0, leaf 12073), (1, leaf 12101)]), (249, branch [(0, leaf 12058), (1, leaf 12102)]), (251, branch [(0, leaf 12065), (1, leaf 12103)]), (253, branch [(0, leaf 12058), (1, leaf 12100)]), (255, branch [(0, leaf 12011), (1, leaf 12021), (3, leaf 12057)])],
  branch [(0, leaf 7195), (1, leaf 7124), (3, leaf 7126), (7, leaf 7196), (15, leaf 7197), (31, leaf 7198), (63, leaf 7199), (127, leaf 7037), (128, leaf 7200), (255, leaf 7038)],
  branch [(0, leaf 7201), (1, leaf 7202), (17, leaf 7203), (81, leaf 7193), (128, leaf 7204), (209, branch [(0, leaf 12105), (1, leaf 12106)]), (211, branch [(0, leaf 12105), (1, leaf 12107)]), (213, leaf 7205), (215, leaf 7171), (217, leaf 7206), (219, leaf 7207), (223, leaf 7173), (241, branch [(0, leaf 12105), (1, leaf 12106)]), (243, branch [(0, leaf 12105), (1, leaf 12108)]), (255, leaf 7038)],
  branch [(0, leaf 7208), (1, leaf 7209), (17, leaf 7210), (81, leaf 7186), (83, leaf 7187), (87, leaf 7188), (95, leaf 7121), (127, leaf 7084), (128, leaf 7211), (129, leaf 7212), (145, leaf 7213), (209, branch [(0, leaf 12109), (1, leaf 12088), (2, leaf 12110)]), (211, branch [(0, leaf 12111), (1, leaf 12090), (2, leaf 12110)]), (213, branch [(0, leaf 12109), (1, leaf 12112), (2, leaf 12110)]), (215, branch [(0, leaf 12113), (1, leaf 12114), (2, leaf 12110)]), (241, branch [(0, leaf 12109), (1, leaf 12088), (2, leaf 12110)]), (243, branch [(0, leaf 12111), (1, leaf 12094), (2, leaf 12110)]), (245, branch [(0, leaf 12109), (1, leaf 12112), (2, leaf 12110)]), (247, branch [(0, leaf 12113), (1, leaf 12114), (2, leaf 12110)]), (249, leaf 7189), (251, leaf 7190), (255, leaf 7086)],
  branch [(0, leaf 7020), (128, branch [(0, leaf 12115), (1, leaf 12116), (2, leaf 12117), (3, leaf 12118), (6, leaf 12119), (7, leaf 12120), (15, leaf 12121), (31, leaf 12122), (63, leaf 12123), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (129, branch [(0, leaf 12127), (1, leaf 12128), (3, leaf 12129), (7, leaf 12130), (15, leaf 12131), (31, leaf 12132), (63, leaf 12133), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (130, branch [(0, leaf 12134), (1, leaf 12116), (2, leaf 12135), (3, leaf 12118), (6, leaf 12136), (7, leaf 12120), (15, leaf 12121), (31, leaf 12122), (63, leaf 12123), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (131, branch [(0, leaf 12137), (1, leaf 12128), (3, leaf 12129), (7, leaf 12138), (15, leaf 12139), (31, leaf 12140), (63, leaf 12141), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (132, leaf 7038), (136, leaf 7086), (144, branch [(0, leaf 12142), (1, leaf 12143), (3, leaf 12144), (7, leaf 12120), (15, leaf 12121), (31, leaf 12122), (63, leaf 12123), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (145, branch [(0, leaf 12127), (1, leaf 12145), (3, leaf 12146), (7, leaf 12130), (15, leaf 12131), (31, leaf 12132), (63, leaf 12133), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (146, branch [(0, leaf 12147), (1, leaf 12143), (3, leaf 12144), (7, leaf 12120), (15, leaf 12121), (31, leaf 12122), (63, leaf 12123), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (147, branch [(0, leaf 12137), (1, leaf 12145), (3, leaf 12146), (7, leaf 12138), (15, leaf 12139), (31, leaf 12140), (63, leaf 12141), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (160, branch [(0, leaf 12115), (1, leaf 12116), (2, leaf 12148), (3, leaf 12149), (7, leaf 12150), (15, leaf 12151), (31, leaf 12152), (63, leaf 12153), (127, leaf 12154), (255, leaf 12155), (511, leaf 12156)]), (161, branch [(0, leaf 12127), (1, leaf 12128), (3, leaf 12157), (7, leaf 12158)]), (162, branch [(0, leaf 12134), (1, leaf 12159), (2, leaf 12160), (3, leaf 12161), (7, leaf 12162), (15, leaf 12163), (31, leaf 12164), (63, leaf 12165), (127, leaf 12166), (255, leaf 12167), (511, leaf 12168)]), (163, branch [(0, leaf 12137), (1, leaf 12169), (3, leaf 12170), (7, leaf 12171), (15, leaf 12172), (31, leaf 12173), (63, leaf 12174), (127, leaf 12166), (255, leaf 12167), (511, leaf 12168)]), (176, branch [(0, leaf 12142), (1, leaf 12143), (3, leaf 12175)]), (177, branch [(0, leaf 12127), (1, leaf 12145), (3, leaf 12175)]), (178, branch [(0, leaf 12147), (1, leaf 12159), (3, leaf 12176)]), (179, branch [(0, leaf 12137), (1, leaf 12169), (3, leaf 12176)]), (192, branch [(0, leaf 12177), (1, leaf 12178), (3, leaf 12179), (7, leaf 12120), (15, leaf 12121), (31, leaf 12122), (63, leaf 12123), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (193, branch [(0, leaf 12127), (1, leaf 12128), (3, leaf 12129), (7, leaf 12130), (15, leaf 12131), (31, leaf 12132), (63, leaf 12133), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (194, branch [(0, leaf 12180), (1, leaf 12178), (3, leaf 12179), (7, leaf 12120), (15, leaf 12121), (31, leaf 12122), (63, leaf 12123), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (195, branch [(0, leaf 12137), (1, leaf 12128), (3, leaf 12129), (7, leaf 12138), (15, leaf 12139), (31, leaf 12140), (63, leaf 12141), (127, leaf 12124), (255, leaf 12125), (511, leaf 12126)]), (208, branch [(0, leaf 12142), (1, leaf 12181), (3, leaf 12182), (7, leaf 12183), (15, leaf 12184), (31, leaf 12185), (63, leaf 12186), (127, leaf 12187), (255, leaf 12188), (511, leaf 12189)]), (209, branch [(0, leaf 12127), (1, leaf 12190), (3, leaf 12191), (7, leaf 12192), (15, leaf 12193), (31, leaf 12194), (63, leaf 12195), (127, leaf 12187), (255, leaf 12188), (511, leaf 12189)]), (210, branch [(0, leaf 12147), (1, leaf 12181), (3, leaf 12182), (7, leaf 12196)]), (211, branch [(0, leaf 12137), (1, leaf 12197), (3, leaf 12198), (7, leaf 12196)]), (224, branch [(0, leaf 12177), (1, leaf 12178), (3, leaf 12199)]), (225, branch [(0, leaf 12127), (1, leaf 12128), (3, leaf 12199)]), (226, branch [(0, leaf 12180), (1, leaf 12159), (3, leaf 12200)]), (227, branch [(0, leaf 12137), (1, leaf 12169), (3, leaf 12200)]), (240, branch [(0, leaf 12142), (1, leaf 12181), (3, leaf 12201)]), (241, branch [(0, leaf 12127), (1, leaf 12190), (3, leaf 12201)]), (242, branch [(0, leaf 12147), (1, leaf 12159), (3, leaf 12176)]), (243, branch [(0, leaf 12137), (1, leaf 12169), (3, leaf 12176)])],
  branch [(0, leaf 7214), (1, leaf 7215), (2, leaf 7216), (3, leaf 7217), (7, leaf 7218), (15, leaf 7219), (31, leaf 7220), (63, leaf 7221), (127, leaf 7222), (255, leaf 7223)],
  branch [(0, leaf 7224), (1, leaf 7225), (2, leaf 7226), (3, leaf 7227), (5, leaf 6693), (6, leaf 7228), (7, leaf 7229), (11, leaf 7230), (13, leaf 7231), (14, leaf 7232), (15, leaf 7233), (23, leaf 7234), (31, leaf 7235), (55, leaf 7236), (63, leaf 7237), (119, leaf 7238), (127, leaf 7239), (247, leaf 7240), (255, branch [(0, leaf 12202), (1, leaf 12203)])],
  branch [(0, leaf 7240), (8, leaf 7224), (9, leaf 7241), (10, leaf 7242), (11, leaf 7243), (15, leaf 7244), (31, leaf 7245), (63, leaf 7246), (127, leaf 7222), (255, leaf 7223)],
  branch [(0, leaf 7247), (1, leaf 7248), (2, leaf 7249), (3, leaf 7217), (7, leaf 7250), (15, leaf 7251), (31, leaf 7252), (63, leaf 7253), (127, leaf 7222), (255, leaf 7223)],
  branch [(0, leaf 7254), (1, leaf 7255), (2, leaf 7256), (3, leaf 7257), (5, leaf 7258), (6, leaf 7259), (7, leaf 7260), (11, leaf 7261), (13, leaf 7262), (14, leaf 7263), (15, leaf 7264), (23, leaf 7265), (31, leaf 7266), (55, leaf 7267), (63, leaf 7268), (119, leaf 7269), (127, leaf 7270), (247, leaf 7271), (255, leaf 7272)],
  branch [(0, leaf 7273), (1, leaf 7215), (2, leaf 7216), (3, leaf 7274), (7, leaf 7218), (15, leaf 7275), (31, leaf 7276), (63, leaf 7277), (127, leaf 7270), (255, leaf 7272)],
  branch [(0, leaf 7278), (1, leaf 7279), (2, leaf 7242), (3, leaf 7280), (7, leaf 7281), (15, leaf 7282), (31, leaf 7283), (63, leaf 7284), (127, leaf 7270), (255, leaf 7272)],
  branch [(0, leaf 7285), (1, leaf 7241), (2, leaf 7286), (3, leaf 7243), (7, leaf 7287), (15, leaf 7244), (31, leaf 7245), (63, leaf 7246), (127, leaf 7222), (255, leaf 7223)],
  branch [(0, leaf 7288), (1, leaf 7289), (2, leaf 7290), (3, leaf 7291), (5, leaf 7292), (6, leaf 7293), (7, leaf 7294), (11, leaf 7261), (13, leaf 7295), (14, leaf 7296), (15, leaf 7275), (23, leaf 7297), (31, leaf 7276), (55, leaf 7298), (63, leaf 7277), (119, leaf 7299), (127, leaf 7270), (247, leaf 7300), (255, leaf 7272)],
  branch [(0, leaf 6766), (1, leaf 7301), (2, leaf 7302), (3, leaf 7303), (5, leaf 7304), (6, leaf 7305), (7, leaf 7306), (11, leaf 7307), (13, leaf 7262), (14, leaf 7308), (15, leaf 7282), (23, leaf 7309), (31, leaf 7283), (55, leaf 7310), (63, leaf 7284), (119, leaf 7311), (127, leaf 7270), (247, leaf 6781), (255, leaf 7272)],
  branch [(0, leaf 7312), (1, leaf 7215), (2, leaf 7242), (3, leaf 7280), (7, leaf 7281), (15, leaf 7282), (31, leaf 7283), (63, leaf 7284), (127, leaf 7270), (255, leaf 7272)],
  branch [(0, leaf 7224), (1, leaf 7241), (2, leaf 7242), (3, leaf 7243), (7, leaf 7287), (15, leaf 7244), (31, leaf 7245), (63, leaf 7246), (127, leaf 7222), (255, leaf 7223)],
  branch [(0, leaf 7313), (1, leaf 7314), (2, leaf 7315), (3, leaf 7316), (5, leaf 7317), (6, leaf 7318), (7, leaf 7319), (11, leaf 7261), (13, leaf 7262), (14, leaf 7263), (15, leaf 7320), (31, leaf 7321), (63, leaf 7322), (71, leaf 7323), (127, leaf 7324), (199, leaf 7325), (255, leaf 7326)],
  branch [(0, leaf 7214), (1, leaf 7215), (2, leaf 7216), (3, leaf 7217), (7, leaf 7218), (15, leaf 7219), (31, leaf 7220), (63, leaf 7221), (127, leaf 7222), (255, leaf 7223)],
  branch [(0, leaf 7288), (1, leaf 7289), (2, leaf 7290), (3, leaf 7291), (5, leaf 7292), (6, leaf 7293), (7, leaf 7294), (11, leaf 7261), (13, leaf 7295), (14, leaf 7296), (15, leaf 7275), (23, leaf 7297), (31, leaf 7276), (55, leaf 7298), (63, leaf 7277), (119, leaf 7299), (127, leaf 7270), (247, leaf 7300), (255, leaf 7272)],
  branch [(0, leaf 6766), (1, leaf 7301), (2, leaf 7302), (3, leaf 7303), (5, leaf 7304), (6, leaf 7305), (7, leaf 7306), (11, leaf 7307), (13, leaf 7262), (14, leaf 7308), (15, leaf 7282), (23, leaf 7309), (31, leaf 7283), (55, leaf 7310), (63, leaf 7284), (119, leaf 7311), (127, leaf 7270), (247, leaf 6781), (255, leaf 7272)],
  branch [(0, leaf 7327), (1, leaf 7328), (2, leaf 7329), (3, leaf 7330), (5, leaf 7331), (6, leaf 7332), (7, leaf 7333), (11, leaf 7334), (13, leaf 7335), (14, leaf 7336), (15, leaf 7337), (23, leaf 7338), (31, leaf 7339), (55, leaf 7340), (63, leaf 7341), (119, leaf 7238), (127, leaf 7324), (247, leaf 7342), (255, leaf 7326)],
  branch [(0, leaf 7312), (1, leaf 7215), (2, leaf 7242), (3, leaf 7280), (7, leaf 7281), (15, leaf 7282), (31, leaf 7283), (63, leaf 7284), (127, leaf 7270), (255, leaf 7272)],
  branch [(0, leaf 7343), (1, leaf 7241), (2, leaf 7216), (3, leaf 7243), (7, leaf 7287), (15, leaf 7244), (31, leaf 7245), (63, leaf 7246), (127, leaf 7222), (255, leaf 7223)],
  branch [(0, leaf 7312), (1, leaf 7344), (2, leaf 7345), (3, leaf 7346), (5, leaf 7347), (6, leaf 7348), (7, leaf 7349), (11, leaf 7307), (13, leaf 7295), (14, leaf 7308), (15, leaf 7282), (23, leaf 7350), (31, leaf 7283), (55, leaf 7351), (63, leaf 7284), (119, leaf 7311), (127, leaf 7270), (247, leaf 6781), (255, leaf 7272)],
  branch [(0, leaf 7224), (1, leaf 7225), (2, leaf 7226), (3, leaf 7227), (5, leaf 6693), (6, leaf 7228), (7, leaf 7229), (11, leaf 7230), (13, leaf 7231), (14, leaf 7232), (15, leaf 7337), (23, leaf 7234), (31, leaf 7339), (55, leaf 7236), (63, leaf 7341), (119, leaf 7238), (127, leaf 7324), (247, leaf 7240), (255, leaf 7326)],
  branch [(0, leaf 7224), (1, leaf 7241), (2, leaf 7242), (3, leaf 7243), (7, leaf 7287), (15, leaf 7244), (31, leaf 7245), (63, leaf 7246), (127, leaf 7222), (255, leaf 7223)],
  branch [(0, leaf 7352), (1, leaf 7279), (2, leaf 7286), (3, leaf 7274), (7, leaf 7353), (15, leaf 7354), (31, leaf 7355), (63, leaf 7356), (127, leaf 7270), (255, leaf 7272)],
  branch [(0, leaf 7357), (1, leaf 7358), (2, leaf 7359), (3, leaf 7360), (5, leaf 7361), (6, leaf 7362), (7, leaf 7363), (11, leaf 7261), (13, leaf 7262), (14, leaf 7263), (15, leaf 7264), (23, leaf 7364), (31, leaf 7266), (55, leaf 7365), (63, leaf 7268), (119, leaf 7366), (127, leaf 7270), (247, leaf 7367), (255, leaf 7272)],
  branch [(0, leaf 7368), (1, leaf 7215), (2, leaf 7216), (3, leaf 7369), (7, leaf 7218), (15, leaf 7275), (31, leaf 7276), (63, leaf 7277), (127, leaf 7270), (255, leaf 7272)],
  branch [(0, leaf 7370), (1, leaf 7371), (2, leaf 7242), (3, leaf 7280), (7, leaf 7281), (15, leaf 7282), (31, leaf 7283), (63, leaf 7284), (127, leaf 7270), (255, leaf 7272)],
  branch [(0, leaf 7247), (1, leaf 7248), (2, leaf 7249), (3, leaf 7217), (7, leaf 7250), (15, leaf 7372), (31, leaf 7373), (63, leaf 7374), (127, leaf 7324), (255, leaf 7326)],
  branch [(0, leaf 7254), (1, leaf 7255), (2, leaf 7256), (3, leaf 7257), (5, leaf 7258), (6, leaf 7259), (7, leaf 7267), (11, leaf 7261), (13, leaf 7262), (14, leaf 7263), (15, leaf 7264), (31, leaf 7266), (63, leaf 7268), (71, leaf 7269), (127, leaf 7270), (199, leaf 7271), (255, leaf 7272)],
  branch [(0, leaf 7273), (1, leaf 7215), (2, leaf 7216), (3, leaf 7274), (7, leaf 7218), (15, leaf 7275), (31, leaf 7276), (63, leaf 7277), (127, leaf 7270), (255, leaf 7272)],
  branch [(0, leaf 7278), (1, leaf 7279), (2, leaf 7242), (3, leaf 7280), (7, leaf 7281), (15, leaf 7282), (31, leaf 7283), (63, leaf 7284), (127, leaf 7270), (255, leaf 7272)],
  branch [(0, leaf 7285), (1, leaf 7241), (2, leaf 7286), (3, leaf 7243), (7, leaf 7287), (15, leaf 7337), (31, leaf 7339), (63, leaf 7341), (127, leaf 7324), (255, leaf 7326)],
  branch [(0, leaf 7288), (1, leaf 7289), (2, leaf 7290), (3, leaf 7291), (5, leaf 7292), (6, leaf 7293), (7, leaf 7294), (11, leaf 7261), (13, leaf 7295), (14, leaf 7296), (15, leaf 7275), (23, leaf 7297), (31, leaf 7276), (55, leaf 7298), (63, leaf 7277), (119, leaf 7299), (127, leaf 7270), (247, leaf 7300), (255, leaf 7272)],
  branch [(0, leaf 6766), (1, leaf 7301), (2, leaf 7302), (3, leaf 7303), (5, leaf 7304), (6, leaf 7305), (7, leaf 7306), (11, leaf 7307), (13, leaf 7262), (14, leaf 7308), (15, leaf 7282), (23, leaf 7309), (31, leaf 7283), (55, leaf 7310), (63, leaf 7284), (119, leaf 7311), (127, leaf 7270), (247, leaf 6781), (255, leaf 7272)],
  branch [(0, leaf 7312), (1, leaf 7215), (2, leaf 7242), (3, leaf 7280), (7, leaf 7281), (15, leaf 7282), (31, leaf 7283), (63, leaf 7284), (127, leaf 7270), (255, leaf 7272)],
  branch [(0, leaf 7224), (1, leaf 7241), (2, leaf 7242), (3, leaf 7243), (7, leaf 7287), (15, leaf 7337), (31, leaf 7339), (63, leaf 7341), (127, leaf 7324), (255, leaf 7326)],
  branch [(0, leaf 7375), (1, leaf 7371), (3, leaf 7369), (7, leaf 7376), (15, leaf 7377), (31, leaf 7378), (63, leaf 7379), (127, leaf 7270), (128, leaf 7380), (255, leaf 7272)],
  branch [(0, leaf 7381), (1, leaf 7279), (3, leaf 7274), (7, leaf 7353), (15, leaf 7354), (31, leaf 7355), (63, leaf 7356), (127, leaf 7270), (128, leaf 7382), (255, leaf 7272)],
  branch [(0, leaf 7383), (1, leaf 7384), (3, leaf 7385), (7, leaf 7386), (23, leaf 7387), (55, leaf 7388), (119, leaf 7389), (127, leaf 7270), (128, leaf 7390), (129, leaf 6872), (131, leaf 7391), (135, leaf 7392), (151, leaf 7393), (183, leaf 7394), (247, branch [(0, leaf 12204), (1, leaf 12205), (2, leaf 12206)]), (255, leaf 7272)],
  branch [(0, leaf 7395), (1, leaf 7215), (3, leaf 7218), (11, leaf 7396), (15, leaf 7275), (31, leaf 7276), (63, leaf 7277), (127, leaf 7270), (128, leaf 7397), (255, leaf 7272)],
  branch [(0, leaf 7398), (1, leaf 7280), (5, leaf 7281), (13, leaf 7399), (15, leaf 7282), (31, leaf 7283), (63, leaf 7284), (127, leaf 7270), (128, leaf 7400), (255, leaf 7272)],
  branch [(0, leaf 7401), (128, branch [(0, leaf 12207), (1, leaf 12208), (3, leaf 12209), (7, leaf 12210), (15, leaf 12211), (31, leaf 12212), (63, leaf 12213), (127, leaf 12214), (255, leaf 12215), (511, leaf 12216)]), (129, branch [(0, leaf 12217), (1, leaf 12218), (3, leaf 12219), (7, leaf 12220), (15, leaf 12221)]), (130, branch [(0, leaf 12222), (1, leaf 12223), (3, leaf 12224), (7, leaf 12225), (15, leaf 12226)]), (131, branch [(0, leaf 12227), (1, leaf 12218), (3, leaf 12228), (7, leaf 12229), (15, leaf 12221)]), (132, branch [(0, leaf 12230), (1, leaf 12231), (3, leaf 12232), (7, leaf 12233), (15, leaf 12234)]), (133, branch [(0, leaf 12217), (1, leaf 12235), (3, leaf 12219), (7, leaf 12220), (15, leaf 12234)]), (134, branch [(0, leaf 12236), (1, leaf 12223), (3, leaf 12224), (7, leaf 12225), (15, leaf 12234)]), (135, branch [(0, leaf 12237), (1, leaf 12235), (3, leaf 12228), (7, leaf 12238), (15, leaf 12234)]), (136, leaf 7272), (144, branch [(0, leaf 12239), (1, leaf 12240), (3, leaf 12241), (7, leaf 12242)]), (145, leaf 7223), (146, branch [(0, leaf 12222), (1, leaf 12240), (3, leaf 12241), (7, leaf 12243)]), (148, branch [(0, leaf 12230), (1, leaf 12240), (3, leaf 12244)]), (150, branch [(0, leaf 12236), (1, leaf 12240), (3, leaf 12244)]), (160, branch [(0, leaf 12245), (1, leaf 12246), (3, leaf 12247), (7, leaf 12248)]), (161, branch [(0, leaf 12217), (1, leaf 12218), (3, leaf 12249), (7, leaf 12250)]), (162, leaf 7402), (164, branch [(0, leaf 12230), (1, leaf 12231), (3, leaf 12251)]), (165, branch [(0, leaf 12217), (1, leaf 12235), (3, leaf 12251)]), (176, branch [(0, leaf 12239), (1, leaf 12252)]), (180, branch [(0, leaf 12230), (1, leaf 12252)]), (192, branch [(0, leaf 12253), (1, leaf 12254), (3, leaf 12255), (7, leaf 12256), (15, leaf 12257), (31, leaf 12258), (63, leaf 12259), (127, leaf 12260), (255, leaf 12261), (511, leaf 12262)]), (193, branch [(0, leaf 12217), (1, leaf 12218), (3, leaf 12219), (7, leaf 12263)]), (194, branch [(0, leaf 12222), (1, leaf 12223), (3, leaf 12224), (7, leaf 12264)]), (195, branch [(0, leaf 12227), (1, leaf 12218), (3, leaf 12228), (7, leaf 12264)]), (196, leaf 7403), (208, branch [(0, leaf 12239), (1, leaf 12240), (3, leaf 12265)]), (210, branch [(0, leaf 12222), (1, leaf 12240), (3, leaf 12265)]), (224, branch [(0, leaf 12245), (1, leaf 12246), (3, leaf 12266)]), (225, branch [(0, leaf 12217), (1, leaf 12218), (3, leaf 12266)]), (240, branch [(0, leaf 12239), (1, leaf 12252)])],
  branch [(0, leaf 7404), (1, leaf 7405), (2, leaf 7406), (3, leaf 7407), (7, leaf 7408), (15, leaf 7409), (31, leaf 7410), (63, leaf 7411), (127, leaf 7412), (255, leaf 7413)],
  branch [(0, leaf 7414), (1, leaf 7405), (2, leaf 7415), (3, leaf 7407), (7, leaf 7408), (15, leaf 7409), (31, leaf 7410), (63, leaf 7411), (127, leaf 7412), (255, leaf 7413)],
  branch [(0, leaf 7416), (1, leaf 7405), (2, leaf 7417), (3, leaf 7407), (7, leaf 7408), (15, leaf 7409), (31, leaf 7410), (63, leaf 7411), (127, leaf 7412), (255, leaf 7413)],
  branch [(0, leaf 7414), (1, leaf 7405), (2, leaf 7415), (3, leaf 7407), (7, leaf 7418), (15, leaf 7419), (31, leaf 7420), (63, leaf 7421), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7424), (1, leaf 7425), (2, leaf 7426), (3, leaf 7427), (7, leaf 7418), (15, leaf 7419), (31, leaf 7420), (63, leaf 7421), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7428), (1, leaf 7429), (2, leaf 7406), (3, leaf 7430), (7, leaf 7431), (15, leaf 7432), (31, leaf 7433), (63, leaf 7434), (127, leaf 7412), (255, leaf 7413)],
  branch [(0, leaf 7435), (1, leaf 7436), (2, leaf 7415), (3, leaf 7437), (7, leaf 7438), (15, leaf 7439), (31, leaf 7440), (63, leaf 7441), (127, leaf 7442), (255, leaf 7443)],
  branch [(0, leaf 7444), (1, leaf 7445), (2, leaf 7417), (3, leaf 7446), (7, leaf 7447), (15, leaf 7448), (31, leaf 7449), (63, leaf 7450), (127, leaf 7442), (255, leaf 7443)],
  branch [(0, leaf 7451), (1, leaf 7405), (2, leaf 7452), (3, leaf 7407), (7, leaf 7408), (15, leaf 7409), (31, leaf 7410), (63, leaf 7411), (127, leaf 7412), (255, leaf 7413)],
  branch [(0, leaf 7453), (1, leaf 7436), (2, leaf 7415), (3, leaf 7437), (7, leaf 7454), (15, leaf 7455), (31, leaf 7456), (63, leaf 7457), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7404), (1, leaf 7405), (2, leaf 7406), (3, leaf 7407), (7, leaf 7418), (15, leaf 7419), (31, leaf 7420), (63, leaf 7421), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7458), (1, leaf 7459), (2, leaf 7426), (3, leaf 7460), (7, leaf 7461), (15, leaf 7462), (31, leaf 7463), (63, leaf 7464), (127, leaf 7442), (255, leaf 7443)],
  branch [(0, leaf 7414), (1, leaf 7405), (2, leaf 7415), (3, leaf 7407), (7, leaf 7418), (15, leaf 7419), (31, leaf 7420), (63, leaf 7421), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7453), (1, leaf 7436), (2, leaf 7415), (3, leaf 7437), (7, leaf 7431), (15, leaf 7465), (31, leaf 7466), (63, leaf 6825), (127, leaf 7467), (255, leaf 7468)],
  branch [(0, leaf 7469), (1, leaf 7429), (2, leaf 7417), (3, leaf 7446), (7, leaf 7470), (15, leaf 7471), (31, leaf 7472), (63, leaf 7473), (127, leaf 7474), (255, leaf 7475)],
  branch [(0, leaf 7404), (1, leaf 7405), (2, leaf 7406), (3, leaf 7407), (7, leaf 7476), (15, leaf 7477), (31, leaf 7478), (63, leaf 7479), (127, leaf 7474), (255, leaf 7475)],
  branch [(0, leaf 7458), (1, leaf 7459), (2, leaf 7480), (3, leaf 7460), (6, leaf 7481), (7, leaf 7461), (15, leaf 7462), (31, leaf 7463), (63, leaf 7464), (127, leaf 7442), (255, leaf 7443)],
  branch [(0, leaf 7482), (1, leaf 7436), (2, leaf 7417), (3, leaf 7446), (7, leaf 7447), (15, leaf 7448), (31, leaf 7449), (63, leaf 7450), (127, leaf 7442), (255, leaf 7443)],
  branch [(0, leaf 7414), (1, leaf 7405), (2, leaf 7415), (3, leaf 7407), (7, leaf 7408), (15, leaf 7483), (31, leaf 7484), (63, leaf 7485), (127, leaf 7467), (255, leaf 7468)],
  branch [(0, leaf 7416), (1, leaf 7405), (2, leaf 7417), (3, leaf 7407), (7, leaf 7476), (15, leaf 7477), (31, leaf 7478), (63, leaf 7479), (127, leaf 7474), (255, leaf 7475)],
  branch [(0, leaf 7458), (1, leaf 7486), (2, leaf 7426), (3, leaf 7487), (5, leaf 7488), (7, leaf 7489), (15, leaf 7490), (31, leaf 7491), (63, leaf 7492), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7414), (1, leaf 7405), (2, leaf 7415), (3, leaf 7407), (7, leaf 7418), (15, leaf 7419), (31, leaf 7420), (63, leaf 7421), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7424), (1, leaf 7425), (2, leaf 7426), (3, leaf 7427), (7, leaf 7418), (15, leaf 7419), (31, leaf 7420), (63, leaf 7421), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7493), (1, leaf 7445), (2, leaf 7452), (3, leaf 7494), (7, leaf 7495), (15, leaf 7496), (31, leaf 7497), (63, leaf 7498), (127, leaf 7442), (255, leaf 7443)],
  branch [(0, leaf 7499), (1, leaf 7429), (2, leaf 7406), (3, leaf 7430), (7, leaf 7500), (15, leaf 7501), (31, leaf 7502), (63, leaf 7503), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7504), (1, leaf 7436), (2, leaf 7415), (3, leaf 7437), (7, leaf 7438), (15, leaf 7439), (31, leaf 7440), (63, leaf 7441), (127, leaf 7442), (255, leaf 7443)],
  branch [(0, leaf 7505), (1, leaf 7405), (2, leaf 7506), (3, leaf 7407), (7, leaf 7418), (15, leaf 7419), (31, leaf 7420), (63, leaf 7421), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7428), (1, leaf 7429), (2, leaf 7406), (3, leaf 7430), (7, leaf 7507), (15, leaf 7508), (31, leaf 7509), (63, leaf 7510), (127, leaf 7474), (255, leaf 7475)],
  branch [(0, leaf 7435), (1, leaf 7436), (2, leaf 7415), (3, leaf 7437), (7, leaf 7438), (15, leaf 7439), (31, leaf 7440), (63, leaf 7441), (127, leaf 7442), (255, leaf 7443)],
  branch [(0, leaf 7444), (1, leaf 7445), (2, leaf 7417), (3, leaf 7446), (7, leaf 7447), (15, leaf 7448), (31, leaf 7449), (63, leaf 7450), (127, leaf 7442), (255, leaf 7443)],
  branch [(0, leaf 7451), (1, leaf 7405), (2, leaf 7452), (3, leaf 7407), (7, leaf 7476), (15, leaf 7477), (31, leaf 7478), (63, leaf 7479), (127, leaf 7474), (255, leaf 7475)],
  branch [(0, leaf 7453), (1, leaf 7436), (2, leaf 7415), (3, leaf 7437), (7, leaf 7454), (15, leaf 7455), (31, leaf 7456), (63, leaf 7457), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7404), (1, leaf 7405), (2, leaf 7406), (3, leaf 7407), (7, leaf 7418), (15, leaf 7419), (31, leaf 7420), (63, leaf 7421), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7458), (1, leaf 7459), (2, leaf 7426), (3, leaf 7460), (7, leaf 7461), (15, leaf 7462), (31, leaf 7463), (63, leaf 7464), (127, leaf 7442), (255, leaf 7443)],
  branch [(0, leaf 7414), (1, leaf 7405), (2, leaf 7415), (3, leaf 7407), (7, leaf 7418), (15, leaf 7419), (31, leaf 7420), (63, leaf 7421), (127, leaf 7422), (255, leaf 7423)],
  branch [(0, leaf 7511), (1, leaf 7512), (3, leaf 7513), (7, leaf 7514), (15, leaf 7515), (31, leaf 7516), (63, leaf 7517), (127, leaf 7442), (128, leaf 7518), (255, leaf 7443)],
  branch [(0, leaf 7519), (1, leaf 7445), (3, leaf 7494), (7, leaf 7495), (15, leaf 7496), (31, leaf 7497), (63, leaf 7498), (127, leaf 7442), (128, leaf 7520), (255, leaf 7443)],
  branch [(0, leaf 7521), (1, leaf 7429), (3, leaf 7430), (7, leaf 7500), (15, leaf 7501), (31, leaf 7502), (63, leaf 7503), (127, leaf 7422), (128, leaf 7522), (255, leaf 7423)],
  branch [(0, leaf 7523), (1, leaf 7436), (3, leaf 7437), (7, leaf 7438), (15, leaf 7439), (31, leaf 7440), (63, leaf 7441), (127, leaf 7442), (128, leaf 7524), (255, leaf 7443)],
  branch [(0, leaf 7525), (2, leaf 7526), (6, leaf 7527), (7, leaf 7418), (15, leaf 7419), (31, leaf 7420), (63, leaf 7421), (127, leaf 7422), (128, leaf 7528), (255, leaf 7423)],
  branch [(0, leaf 7529), (128, branch [(0, leaf 12267), (1, leaf 12268), (3, leaf 12269), (7, leaf 12270), (15, leaf 12271), (31, leaf 12272), (63, leaf 12273), (127, leaf 12274), (255, leaf 12275), (511, leaf 12276)]), (129, branch [(0, leaf 12277), (1, leaf 12278), (3, leaf 12279), (7, leaf 12280)]), (130, branch [(0, leaf 12281), (1, leaf 12282), (3, leaf 12283), (7, leaf 12284)]), (131, branch [(0, leaf 12285), (1, leaf 12278), (3, leaf 12286), (7, leaf 12284)]), (132, leaf 7443), (136, leaf 7530), (144, branch [(0, leaf 12287), (1, leaf 12288), (3, leaf 12289)]), (145, leaf 7413), (146, branch [(0, leaf 12281), (1, leaf 12288), (3, leaf 12290)]), (160, branch [(0, leaf 12291), (1, leaf 12292), (3, leaf 12293)]), (161, branch [(0, leaf 12277), (1, leaf 12278), (3, leaf 12294)]), (162, leaf 7531), (176, branch [(0, leaf 12287), (1, leaf 12288), (3, leaf 12295)]), (192, branch [(0, leaf 12296), (1, leaf 12297), (3, leaf 12298), (7, leaf 12270), (15, leaf 12271), (31, leaf 12272), (63, leaf 12273), (127, leaf 12274), (255, leaf 12275), (511, leaf 12276)]), (193, branch [(0, leaf 12277), (1, leaf 12278), (3, leaf 12279), (7, leaf 12280)]), (194, branch [(0, leaf 12281), (1, leaf 12282), (3, leaf 12283), (7, leaf 12284)]), (195, branch [(0, leaf 12285), (1, leaf 12278), (3, leaf 12286), (7, leaf 12284)]), (208, branch [(0, leaf 12287), (1, leaf 12288), (3, leaf 12299)]), (210, branch [(0, leaf 12281), (1, leaf 12288), (3, leaf 12290)]), (224, branch [(0, leaf 12291), (1, leaf 12292), (3, leaf 12300)]), (225, branch [(0, leaf 12277), (1, leaf 12278), (3, leaf 12294)]), (240, branch [(0, leaf 12287), (1, leaf 12288), (3, leaf 12295)])],
  branch [(0, leaf 7532), (1, leaf 7533), (2, leaf 7534), (3, leaf 7535), (5, leaf 7536), (6, leaf 7537), (7, leaf 7538), (11, leaf 7539), (13, leaf 7540), (14, leaf 7541), (15, leaf 7542), (23, leaf 7543), (31, leaf 7544), (55, leaf 7545), (63, leaf 7546), (119, leaf 7547), (127, leaf 7548), (247, leaf 7549), (255, leaf 7550)],
  branch [(0, leaf 7551), (1, leaf 7552), (2, leaf 7553), (3, leaf 7554), (5, leaf 7555), (6, leaf 7556), (7, leaf 7557), (11, leaf 7558), (13, leaf 7559), (14, leaf 7560), (15, leaf 7561), (23, leaf 7562), (27, leaf 7563), (31, leaf 7564), (55, leaf 7565), (59, leaf 7566), (63, leaf 7567), (119, leaf 7568), (123, leaf 7569), (127, leaf 7570), (247, leaf 7571), (251, leaf 7572), (255, branch [(0, leaf 12301), (1, leaf 12302), (3, leaf 12303), (7, leaf 12304)])],
  branch [(0, leaf 7573), (1, leaf 7574), (2, leaf 7575), (3, leaf 7576), (6, leaf 7577), (7, leaf 7578), (15, leaf 7579), (31, leaf 7580), (63, leaf 7581), (127, leaf 7582), (255, leaf 7583)],
  branch [(0, leaf 7584), (1, leaf 7585), (2, leaf 7586), (3, leaf 7587), (5, leaf 7588), (6, leaf 7589), (7, leaf 7590), (11, leaf 7591), (13, leaf 7592), (14, leaf 7541), (15, leaf 7542), (23, leaf 7593), (31, leaf 7544), (55, leaf 7594), (63, leaf 7546), (119, leaf 7595), (127, leaf 7548), (247, leaf 7596), (255, leaf 7550)],
  branch [(0, leaf 7597), (1, leaf 7598), (2, leaf 7599), (3, leaf 7600), (6, leaf 7601), (7, leaf 7602), (15, leaf 7603), (31, leaf 7604), (63, leaf 7605), (127, leaf 7582), (255, leaf 7583)],
  branch [(0, leaf 7532), (1, leaf 7533), (2, leaf 7534), (3, leaf 7535), (5, leaf 7536), (6, leaf 7537), (7, leaf 7538), (11, leaf 7539), (13, leaf 7540), (14, leaf 7541), (15, leaf 7542), (23, leaf 7543), (31, leaf 7544), (55, leaf 7545), (63, leaf 7546), (119, leaf 7547), (127, leaf 7548), (247, leaf 7549), (255, leaf 7550)],
  branch [(0, leaf 7606), (1, leaf 7574), (2, leaf 7607), (3, leaf 7576), (6, leaf 7601), (7, leaf 7602), (15, leaf 7603), (31, leaf 7604), (63, leaf 7605), (127, leaf 7582), (255, leaf 7583)],
  branch [(0, leaf 7608), (1, leaf 7609), (2, leaf 7610), (3, leaf 7611), (6, leaf 7577), (7, leaf 7612), (15, leaf 7613), (31, leaf 7614), (63, leaf 7615), (127, leaf 7582), (255, leaf 7583)],
  branch [(0, leaf 7551), (1, leaf 7616), (2, leaf 7553), (3, leaf 7617), (5, leaf 7618), (6, leaf 7556), (7, leaf 7619), (11, leaf 7620), (13, leaf 7621), (14, leaf 7560), (15, leaf 7561), (23, leaf 7622), (27, leaf 7623), (31, leaf 7624), (55, leaf 7625), (59, leaf 7626), (63, leaf 7567), (119, leaf 7595), (123, leaf 7627), (127, leaf 7570), (247, leaf 7628), (251, leaf 7629), (255, branch [(0, leaf 12301), (1, leaf 12302), (3, leaf 12305)])],
  branch [(0, leaf 7630), (1, leaf 7631), (2, leaf 7632), (3, leaf 7633), (5, leaf 7634), (6, leaf 7635), (7, leaf 7636), (11, leaf 7591), (13, leaf 7592), (14, leaf 7637), (15, leaf 7638), (23, leaf 7639), (31, leaf 7640), (55, leaf 7641), (63, leaf 7642), (119, leaf 7595), (127, leaf 7548), (247, leaf 7643), (255, leaf 7550)],
  branch [(0, leaf 7551), (1, leaf 7644), (2, leaf 7553), (3, leaf 7645), (6, leaf 7556), (7, leaf 7646), (14, leaf 7560), (15, leaf 7561), (17, leaf 7647), (19, leaf 7648), (23, leaf 7649), (31, leaf 7567), (81, leaf 7650), (83, leaf 7651), (87, leaf 7652), (95, leaf 7570), (209, branch [(0, leaf 12306), (1, leaf 12307), (17, leaf 12308), (81, leaf 12309), (209, leaf 12310), (465, branch [(0, leaf 7280), (1, leaf 7281)]), (467, branch [(0, leaf 7280), (1, leaf 7281)]), (469, leaf 12311), (473, leaf 12312), (497, branch [(0, leaf 7280), (1, leaf 7281)]), (499, branch [(0, leaf 7280), (1, leaf 7281)])]), (211, branch [(0, leaf 12313), (1, leaf 12314), (17, leaf 12315), (81, leaf 12316), (209, leaf 12317), (465, branch [(0, leaf 7282), (1, leaf 7283)]), (467, branch [(0, leaf 7282), (1, leaf 7283)]), (469, leaf 12318), (473, leaf 12319), (497, branch [(0, leaf 7282), (1, leaf 7283)]), (499, branch [(0, leaf 7282), (1, leaf 7283)])]), (213, branch [(0, leaf 12306), (1, leaf 12320)]), (215, branch [(0, leaf 12321), (1, leaf 12322)]), (217, branch [(0, leaf 12306), (1, leaf 12323)]), (219, branch [(0, leaf 12313), (1, leaf 12324)]), (221, branch [(0, leaf 12306), (1, leaf 12320)]), (223, branch [(0, leaf 12301), (1, leaf 12325)]), (241, branch [(0, leaf 12306), (1, leaf 12307), (17, leaf 12308), (81, leaf 12309), (209, leaf 12310), (465, branch [(0, leaf 7280), (1, leaf 7284)]), (467, branch [(0, leaf 7280), (1, leaf 7285)]), (469, leaf 12311), (473, leaf 12312), (497, branch [(0, leaf 7280), (1, leaf 7284)]), (499, branch [(0, leaf 7280), (1, leaf 7285)])]), (243, branch [(0, leaf 12313), (1, leaf 12314), (17, leaf 12315), (81, leaf 12316), (209, leaf 12317), (465, branch [(0, leaf 7282), (1, leaf 7286)]), (467, branch [(0, leaf 7282), (1, leaf 7287)]), (469, leaf 12318), (473, leaf 12319), (497, branch [(0, leaf 7282), (1, leaf 7286)]), (499, branch [(0, leaf 7282), (1, leaf 7287)])]), (245, branch [(0, leaf 12306), (1, leaf 12320)]), (247, branch [(0, leaf 12321), (1, leaf 12322)]), (249, branch [(0, leaf 12306), (1, leaf 12323)]), (251, branch [(0, leaf 12313), (1, leaf 12324)]), (253, branch [(0, leaf 12306), (1, leaf 12320)]), (255, branch [(0, leaf 12301), (1, leaf 12326), (3, leaf 12327), (7, leaf 12328)])],
  branch [(0, leaf 7551), (1, leaf 7552), (2, leaf 7553), (3, leaf 7554), (5, leaf 7555), (6, leaf 7556), (7, leaf 7557), (11, leaf 7558), (13, leaf 7559), (14, leaf 7560), (15, leaf 7561), (23, leaf 7562), (27, leaf 7563), (31, leaf 7564), (55, leaf 7565), (59, leaf 7566), (63, leaf 7567), (119, leaf 7568), (123, leaf 7569), (127, leaf 7570), (247, leaf 7571), (251, leaf 7572), (255, branch [(0, leaf 12301), (1, leaf 12302), (3, leaf 12329)])],
  branch [(0, leaf 7653), (1, leaf 7654), (2, leaf 7655), (3, leaf 7656), (6, leaf 7657), (7, leaf 7658), (14, leaf 7659), (15, leaf 7660), (17, leaf 7661), (19, leaf 7662), (23, leaf 7663), (31, leaf 7664), (81, leaf 7665), (83, leaf 7666), (87, leaf 7667), (95, leaf 7570), (209, branch [(0, leaf 12330), (1, leaf 12331), (17, leaf 12332), (81, leaf 12333), (209, leaf 12334), (465, branch [(0, leaf 7288), (1, leaf 7289)]), (467, branch [(0, leaf 7288), (1, leaf 7290)]), (469, leaf 12335), (473, leaf 12336), (497, branch [(0, leaf 7288), (1, leaf 7289)]), (499, branch [(0, leaf 7288), (1, leaf 7290)])]), (211, branch [(0, leaf 12337), (1, leaf 12338), (17, leaf 12339), (81, leaf 12340), (209, leaf 12341), (465, branch [(0, leaf 7291), (1, leaf 7292)]), (467, branch [(0, leaf 7291), (1, leaf 7293)]), (469, leaf 12342), (473, leaf 12343), (497, branch [(0, leaf 7291), (1, leaf 7292)]), (499, branch [(0, leaf 7291), (1, leaf 7293)])]), (213, branch [(0, leaf 12330), (1, leaf 12344)]), (215, branch [(0, leaf 12345), (1, leaf 12346)]), (217, branch [(0, leaf 12330), (1, leaf 12347)]), (219, branch [(0, leaf 12337), (1, leaf 12348)]), (221, branch [(0, leaf 12330), (1, leaf 12344)]), (223, branch [(0, leaf 12349), (1, leaf 12350)]), (241, branch [(0, leaf 12330), (1, leaf 12331), (17, leaf 12332), (81, leaf 12333), (209, leaf 12334), (465, branch [(0, leaf 7288), (1, leaf 7294)]), (467, branch [(0, leaf 7288), (1, leaf 7295)]), (469, leaf 12335), (473, leaf 12336), (497, branch [(0, leaf 7288), (1, leaf 7294)]), (499, branch [(0, leaf 7288), (1, leaf 7295)])]), (243, branch [(0, leaf 12337), (1, leaf 12338), (17, leaf 12339), (81, leaf 12340), (209, leaf 12341), (465, branch [(0, leaf 7291), (1, leaf 7296)]), (467, branch [(0, leaf 7291), (1, leaf 7297)]), (469, leaf 12342), (473, leaf 12343), (497, branch [(0, leaf 7291), (1, leaf 7296)]), (499, branch [(0, leaf 7291), (1, leaf 7297)])]), (245, branch [(0, leaf 12330), (1, leaf 12344)]), (247, branch [(0, leaf 12345), (1, leaf 12346)]), (249, branch [(0, leaf 12330), (1, leaf 12347)]), (251, branch [(0, leaf 12337), (1, leaf 12348)]), (253, branch [(0, leaf 12330), (1, leaf 12344)]), (255, branch [(0, leaf 12349), (1, leaf 12351), (3, leaf 12352)])],
  branch [(0, leaf 7668), (1, leaf 7598), (2, leaf 7669), (3, leaf 7600), (6, leaf 7670), (7, leaf 7671), (15, leaf 7672), (31, leaf 7673), (63, leaf 7674), (127, leaf 7582), (255, leaf 7583)],
  branch [(0, leaf 7675), (1, leaf 7574), (2, leaf 7676), (3, leaf 7576), (6, leaf 7577), (7, leaf 7578), (15, leaf 7579), (31, leaf 7580), (63, leaf 7581), (127, leaf 7582), (255, leaf 7583)],
  branch [(0, leaf 7677), (1, leaf 7585), (2, leaf 7678), (3, leaf 7587), (5, leaf 7588), (6, leaf 7679), (7, leaf 7590), (11, leaf 7591), (13, leaf 7592), (14, leaf 7541), (15, leaf 7542), (23, leaf 7593), (31, leaf 7544), (55, leaf 7594), (63, leaf 7546), (119, leaf 7595), (127, leaf 7548), (247, leaf 7596), (255, leaf 7550)],
  branch [(0, leaf 7680), (1, leaf 7598), (2, leaf 7681), (3, leaf 7600), (6, leaf 7601), (7, leaf 7602), (15, leaf 7603), (31, leaf 7604), (63, leaf 7605), (127, leaf 7582), (255, leaf 7583)],
  branch [(0, leaf 7573), (1, leaf 7574), (2, leaf 7575), (3, leaf 7576), (6, leaf 7577), (7, leaf 7578), (15, leaf 7579), (31, leaf 7580), (63, leaf 7581), (127, leaf 7582), (255, leaf 7583)],
  branch [(0, leaf 7584), (1, leaf 7682), (2, leaf 7586), (3, leaf 7683), (6, leaf 7589), (7, leaf 7684), (14, leaf 7541), (15, leaf 7542), (17, leaf 7685), (19, leaf 7686), (23, leaf 7687), (31, leaf 7544), (63, leaf 7546), (81, leaf 7688), (83, leaf 7689), (87, leaf 7690), (127, leaf 7548), (209, branch [(0, leaf 12353), (1, leaf 12354)]), (211, branch [(0, leaf 12355), (1, leaf 12356)]), (213, branch [(0, leaf 12353), (1, leaf 12357)]), (215, branch [(0, leaf 12358), (1, leaf 12359)]), (241, branch [(0, leaf 12353), (1, leaf 12354)]), (243, branch [(0, leaf 12355), (1, leaf 12360)]), (245, branch [(0, leaf 12353), (1, leaf 12357)]), (247, branch [(0, leaf 12358), (1, leaf 12359)]), (249, leaf 7691), (251, leaf 7692), (255, leaf 7550)],
  branch [(0, leaf 7597), (1, leaf 7693), (2, leaf 7599), (6, leaf 7601), (17, leaf 7694), (81, leaf 7695), (209, branch [(0, leaf 12361), (1, leaf 12362)]), (211, branch [(0, leaf 12361), (1, leaf 12363)]), (213, leaf 7696), (215, leaf 7602), (217, leaf 7697), (219, leaf 7698), (223, leaf 7604), (241, branch [(0, leaf 12361), (1, leaf 12362)]), (243, branch [(0, leaf 12361), (1, leaf 12364)]), (255, leaf 7583)],
  branch [(0, leaf 7532), (1, leaf 7533), (2, leaf 7534), (3, leaf 7535), (5, leaf 7536), (6, leaf 7537), (7, leaf 7538), (11, leaf 7539), (13, leaf 7540), (14, leaf 7541), (15, leaf 7542), (23, leaf 7543), (31, leaf 7544), (55, leaf 7545), (63, leaf 7546), (119, leaf 7547), (127, leaf 7548), (247, leaf 7549), (255, leaf 7550)],
  branch [(0, leaf 7606), (1, leaf 7574), (2, leaf 7607), (3, leaf 7576), (6, leaf 7601), (7, leaf 7602), (15, leaf 7603), (31, leaf 7604), (63, leaf 7605), (127, leaf 7582), (255, leaf 7583)],
  branch [(0, leaf 7608), (1, leaf 7609), (2, leaf 7610), (3, leaf 7611), (6, leaf 7577), (7, leaf 7612), (15, leaf 7613), (31, leaf 7614), (63, leaf 7615), (127, leaf 7582), (255, leaf 7583)],
  branch [(0, leaf 7551), (1, leaf 7644), (2, leaf 7553), (3, leaf 7645), (6, leaf 7556), (7, leaf 7646), (14, leaf 7560), (15, leaf 7561), (17, leaf 7647), (19, leaf 7648), (23, leaf 7649), (31, leaf 7567), (81, leaf 7650), (83, leaf 7651), (87, leaf 7652), (95, leaf 7570), (209, branch [(0, leaf 12306), (1, leaf 12307), (17, leaf 12308), (81, leaf 12309), (209, leaf 12310), (465, branch [(0, leaf 7280), (1, leaf 7298)]), (467, branch [(0, leaf 7280), (1, leaf 7299)]), (469, leaf 12365), (473, leaf 12366), (497, branch [(0, leaf 7280), (1, leaf 7298)]), (499, branch [(0, leaf 7280), (1, leaf 7299)])]), (211, branch [(0, leaf 12313), (1, leaf 12314), (17, leaf 12315), (81, leaf 12316), (209, leaf 12317), (465, branch [(0, leaf 7282), (1, leaf 7300)]), (467, branch [(0, leaf 7282), (1, leaf 7301)]), (469, leaf 12367), (473, leaf 12368), (497, branch [(0, leaf 7282), (1, leaf 7300)]), (499, branch [(0, leaf 7282), (1, leaf 7301)])]), (213, branch [(0, leaf 12306), (1, leaf 12369)]), (215, branch [(0, leaf 12321), (1, leaf 12370)]), (217, branch [(0, leaf 12306), (1, leaf 12371)]), (219, branch [(0, leaf 12313), (1, leaf 12372)]), (221, branch [(0, leaf 12306), (1, leaf 12369)]), (223, branch [(0, leaf 12301), (1, leaf 12373)]), (241, branch [(0, leaf 12306), (1, leaf 12307), (17, leaf 12308), (81, leaf 12309), (209, leaf 12310), (465, branch [(0, leaf 7280), (1, leaf 7284)]), (467, branch [(0, leaf 7280), (1, leaf 7285)]), (469, leaf 12365), (473, leaf 12366), (497, branch [(0, leaf 7280), (1, leaf 7284)]), (499, branch [(0, leaf 7280), (1, leaf 7285)])]), (243, branch [(0, leaf 12313), (1, leaf 12314), (17, leaf 12315), (81, leaf 12316), (209, leaf 12317), (465, branch [(0, leaf 7282), (1, leaf 7286)]), (467, branch [(0, leaf 7282), (1, leaf 7287)]), (469, leaf 12367), (473, leaf 12368), (497, branch [(0, leaf 7282), (1, leaf 7286)]), (499, branch [(0, leaf 7282), (1, leaf 7287)])]), (245, branch [(0, leaf 12306), (1, leaf 12369)]), (247, branch [(0, leaf 12321), (1, leaf 12370)]), (249, branch [(0, leaf 12306), (1, leaf 12371)]), (251, branch [(0, leaf 12313), (1, leaf 12372)]), (253, branch [(0, leaf 12306), (1, leaf 12369)]), (255, branch [(0, leaf 12301), (1, leaf 12302), (3, leaf 12305)])],
  branch [(0, leaf 7630), (1, leaf 7699), (2, leaf 7632), (3, leaf 7700), (6, leaf 7635), (7, leaf 7701), (14, leaf 7637), (15, leaf 7638), (17, leaf 7702), (19, leaf 7703), (23, leaf 7704), (31, leaf 7640), (63, leaf 7642), (81, leaf 7665), (83, leaf 7666), (87, leaf 7667), (127, leaf 7548), (209, branch [(0, leaf 12374), (1, leaf 12362)]), (211, branch [(0, leaf 12375), (1, leaf 12363)]), (213, branch [(0, leaf 12374), (1, leaf 12344)]), (215, branch [(0, leaf 12376), (1, leaf 12346)]), (241, branch [(0, leaf 12374), (1, leaf 12362)]), (243, branch [(0, leaf 12375), (1, leaf 12364)]), (245, branch [(0, leaf 12374), (1, leaf 12344)]), (247, branch [(0, leaf 12376), (1, leaf 12346)]), (249, leaf 7697), (251, leaf 7698), (255, leaf 7550)],
  branch [(0, leaf 7705), (1, leaf 7598), (3, leaf 7600), (7, leaf 7706), (15, leaf 7707), (31, leaf 7708), (63, leaf 7709), (127, leaf 7582), (128, leaf 7710), (255, leaf 7583)],
  branch [(0, leaf 7711), (1, leaf 7712), (17, leaf 7713), (81, leaf 7695), (128, leaf 7714), (209, branch [(0, leaf 12377), (1, leaf 12378)]), (211, branch [(0, leaf 12377), (1, leaf 12379)]), (213, leaf 7715), (215, leaf 7671), (217, leaf 7716), (219, leaf 7717), (223, leaf 7673), (241, branch [(0, leaf 12377), (1, leaf 12378)]), (243, branch [(0, leaf 12377), (1, leaf 12380)]), (255, leaf 7583)],
  branch [(0, leaf 7718), (1, leaf 7574), (3, leaf 7576), (7, leaf 7578), (15, leaf 7579), (31, leaf 7580), (63, leaf 7581), (127, leaf 7582), (128, leaf 7719), (255, leaf 7583)],
  branch [(0, leaf 7720), (1, leaf 7721), (17, leaf 7722), (81, leaf 7688), (83, leaf 7689), (87, leaf 7690), (95, leaf 7544), (127, leaf 7548), (128, leaf 7723), (129, leaf 7724), (145, leaf 7725), (209, branch [(0, leaf 12381), (1, leaf 12354), (2, leaf 12382)]), (211, branch [(0, leaf 12383), (1, leaf 12356), (2, leaf 12382)]), (213, branch [(0, leaf 12381), (1, leaf 12384), (2, leaf 12382)]), (215, branch [(0, leaf 12385), (1, leaf 12386), (2, leaf 12382)]), (241, branch [(0, leaf 12381), (1, leaf 12354), (2, leaf 12382)]), (243, branch [(0, leaf 12383), (1, leaf 12360), (2, leaf 12382)]), (245, branch [(0, leaf 12381), (1, leaf 12384), (2, leaf 12382)]), (247, branch [(0, leaf 12385), (1, leaf 12386), (2, leaf 12382)]), (249, leaf 7691), (251, leaf 7692), (255, leaf 7550)],
  branch [(0, leaf 7726), (1, leaf 7693), (17, leaf 7694), (81, leaf 7695), (128, leaf 7727), (209, branch [(0, leaf 12361), (1, leaf 12362)]), (211, branch [(0, leaf 12361), (1, leaf 12363)]), (213, leaf 7696), (215, leaf 7602), (217, leaf 7697), (219, leaf 7698), (223, leaf 7604), (241, branch [(0, leaf 12361), (1, leaf 12362)]), (243, branch [(0, leaf 12361), (1, leaf 12364)]), (255, leaf 7583)],
  branch [(0, leaf 7728), (128, branch [(0, leaf 12387), (1, leaf 12388), (2, leaf 12389), (3, leaf 12390), (6, leaf 12391), (7, leaf 12392), (15, leaf 12393), (31, leaf 12394), (63, leaf 12395), (127, leaf 12396), (255, leaf 12397), (511, leaf 12398)]), (129, branch [(0, leaf 12399), (1, leaf 12400), (3, leaf 12401), (7, leaf 12402), (15, leaf 12403)]), (130, branch [(0, leaf 12404), (1, leaf 12388), (2, leaf 12405), (3, leaf 12390), (6, leaf 12406), (7, leaf 12392), (15, leaf 12393), (31, leaf 12394), (63, leaf 12395), (127, leaf 12396), (255, leaf 12397), (511, leaf 12398)]), (131, branch [(0, leaf 12407), (1, leaf 12400), (3, leaf 12401), (7, leaf 12408), (15, leaf 12403)]), (132, leaf 7583), (136, leaf 7550), (144, branch [(0, leaf 12409), (1, leaf 12410), (3, leaf 12411), (7, leaf 12412)]), (145, branch [(0, leaf 12399), (1, leaf 12413), (3, leaf 12414), (7, leaf 12412)]), (146, branch [(0, leaf 12415), (1, leaf 12410), (3, leaf 12411), (7, leaf 12412)]), (147, branch [(0, leaf 12407), (1, leaf 12413), (3, leaf 12414), (7, leaf 12412)]), (160, branch [(0, leaf 12416), (1, leaf 12417), (3, leaf 12418), (7, leaf 12419), (15, leaf 12420), (31, leaf 12421), (63, leaf 12422), (127, leaf 12423), (255, leaf 12424), (511, leaf 12425)]), (161, branch [(0, leaf 12399), (1, leaf 12400), (3, leaf 12426), (7, leaf 12427)]), (162, branch [(0, leaf 12428), (1, leaf 12429), (3, leaf 12430), (7, leaf 12431)]), (163, branch [(0, leaf 12407), (1, leaf 12432), (3, leaf 12433), (7, leaf 12431)]), (176, branch [(0, leaf 12409), (1, leaf 12410), (3, leaf 12434)]), (177, branch [(0, leaf 12399), (1, leaf 12413), (3, leaf 12434)]), (178, branch [(0, leaf 12415), (1, leaf 12429), (3, leaf 12435)]), (179, branch [(0, leaf 12407), (1, leaf 12432), (3, leaf 12435)]), (192, branch [(0, leaf 12436), (1, leaf 12437), (3, leaf 12438), (7, leaf 12392), (15, leaf 12393), (31, leaf 12394), (63, leaf 12395), (127, leaf 12396), (255, leaf 12397), (511, leaf 12398)]), (193, branch [(0, leaf 12399), (1, leaf 12400), (3, leaf 12401), (7, leaf 12402), (15, leaf 12403)]), (194, branch [(0, leaf 12439), (1, leaf 12437), (3, leaf 12438), (7, leaf 12392), (15, leaf 12393), (31, leaf 12394), (63, leaf 12395), (127, leaf 12396), (255, leaf 12397), (511, leaf 12398)]), (195, branch [(0, leaf 12407), (1, leaf 12400), (3, leaf 12401), (7, leaf 12408), (15, leaf 12403)]), (208, branch [(0, leaf 12409), (1, leaf 12440), (3, leaf 12441), (7, leaf 12442)]), (209, branch [(0, leaf 12399), (1, leaf 12443), (3, leaf 12444), (7, leaf 12442)]), (210, branch [(0, leaf 12415), (1, leaf 12440), (3, leaf 12441), (7, leaf 12442)]), (211, branch [(0, leaf 12407), (1, leaf 12445), (3, leaf 12446), (7, leaf 12442)]), (224, branch [(0, leaf 12416), (1, leaf 12417), (3, leaf 12447)]), (225, branch [(0, leaf 12399), (1, leaf 12400), (3, leaf 12447)]), (226, branch [(0, leaf 12428), (1, leaf 12429), (3, leaf 12448)]), (227, branch [(0, leaf 12407), (1, leaf 12432), (3, leaf 12448)]), (240, branch [(0, leaf 12409), (1, leaf 12440), (3, leaf 12449)]), (241, branch [(0, leaf 12399), (1, leaf 12443), (3, leaf 12449)]), (242, branch [(0, leaf 12415), (1, leaf 12429), (3, leaf 12435)]), (243, branch [(0, leaf 12407), (1, leaf 12432), (3, leaf 12435)])],
  branch [(0, leaf 7729), (1, leaf 7730), (2, leaf 7731), (3, leaf 7732), (5, leaf 7733), (6, leaf 7734), (7, leaf 7735), (11, leaf 6669), (13, leaf 6670), (14, leaf 6671), (15, leaf 7736), (23, leaf 7737), (31, leaf 7738), (55, leaf 7739), (63, leaf 7083), (119, leaf 7740), (127, leaf 7741), (247, leaf 7742), (255, leaf 7743)],
  branch [(0, leaf 7744), (1, leaf 6681), (2, leaf 6682), (3, leaf 6683), (7, leaf 7745), (15, leaf 7746), (31, leaf 7747), (63, leaf 7036), (127, leaf 7748), (255, leaf 7749)],
  branch [(0, leaf 7750), (1, leaf 6738), (2, leaf 6746), (3, leaf 6733), (7, leaf 7751), (15, leaf 7752), (31, leaf 7753), (63, leaf 7109), (127, leaf 7748), (255, leaf 7749)],
  branch [(0, leaf 7754), (1, leaf 7755), (2, leaf 7756), (3, leaf 7757), (5, leaf 7758), (6, leaf 7759), (7, leaf 6841), (11, leaf 7760), (13, leaf 7761), (14, leaf 6722), (15, leaf 7762), (23, leaf 6842), (31, leaf 7763), (55, leaf 6843), (63, leaf 7122), (119, leaf 6844), (127, leaf 7741), (247, leaf 6845), (255, leaf 7743)],
  branch [(0, leaf 7764), (1, leaf 6854), (2, leaf 6682), (3, leaf 6847), (7, leaf 7765), (15, leaf 7766), (31, leaf 7767), (63, leaf 7768), (127, leaf 7748), (255, leaf 7749)],
  branch [(0, leaf 7769), (1, leaf 6854), (2, leaf 6739), (3, leaf 6847), (7, leaf 7770), (15, leaf 7771), (31, leaf 7772), (63, leaf 7131), (127, leaf 7748), (255, leaf 7749)],
  branch [(0, leaf 7773), (1, leaf 7774), (2, leaf 7775), (3, leaf 7776), (5, leaf 7777), (6, leaf 7778), (7, leaf 6719), (11, leaf 7779), (13, leaf 7780), (14, leaf 6722), (15, leaf 7762), (23, leaf 7781), (31, leaf 7763), (55, leaf 6726), (63, leaf 7122), (119, leaf 7782), (127, leaf 7741), (247, leaf 6730), (255, leaf 7743)],
  branch [(0, leaf 7783), (1, leaf 6738), (2, leaf 6682), (3, leaf 6733), (7, leaf 7765), (15, leaf 7766), (31, leaf 7767), (63, leaf 7768), (127, leaf 7748), (255, leaf 7749)],
  branch [(0, leaf 7784), (1, leaf 6681), (2, leaf 6746), (3, leaf 6683), (7, leaf 7745), (15, leaf 7746), (31, leaf 7747), (63, leaf 7036), (127, leaf 7748), (255, leaf 7749)],
  branch [(0, leaf 7785), (1, leaf 7786), (2, leaf 7787), (3, leaf 7042), (5, leaf 7788), (6, leaf 7789), (7, leaf 7790), (11, leaf 7760), (13, leaf 7761), (14, leaf 6756), (15, leaf 6757), (23, leaf 7791), (31, leaf 6759), (55, leaf 7053), (63, leaf 6761), (119, leaf 6844), (127, leaf 6763), (247, leaf 6845), (255, leaf 6765)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 1024) (leaf 0))

private theorem checked1024_1028 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1028) :
    checkRoot i = true :=
  checkBlock_sound (start := 1024) (count := 4) (by decide +kernel) i hl hh
private theorem checked1028_1032 (i : Nat) (hl : 1028 ≤ i) (hh : i < 1032) :
    checkRoot i = true :=
  checkBlock_sound (start := 1028) (count := 4) (by decide +kernel) i hl hh
private theorem checked1024_1032 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1032) :
    checkRoot i = true :=
  replay_split checked1024_1028 checked1028_1032 i hl hh
private theorem checked1032_1036 (i : Nat) (hl : 1032 ≤ i) (hh : i < 1036) :
    checkRoot i = true :=
  checkBlock_sound (start := 1032) (count := 4) (by decide +kernel) i hl hh
private theorem checked1036_1040 (i : Nat) (hl : 1036 ≤ i) (hh : i < 1040) :
    checkRoot i = true :=
  checkBlock_sound (start := 1036) (count := 4) (by decide +kernel) i hl hh
private theorem checked1032_1040 (i : Nat) (hl : 1032 ≤ i) (hh : i < 1040) :
    checkRoot i = true :=
  replay_split checked1032_1036 checked1036_1040 i hl hh
private theorem checked1024_1040 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1040) :
    checkRoot i = true :=
  replay_split checked1024_1032 checked1032_1040 i hl hh
private theorem checked1040_1044 (i : Nat) (hl : 1040 ≤ i) (hh : i < 1044) :
    checkRoot i = true :=
  checkBlock_sound (start := 1040) (count := 4) (by decide +kernel) i hl hh
private theorem checked1044_1048 (i : Nat) (hl : 1044 ≤ i) (hh : i < 1048) :
    checkRoot i = true :=
  checkBlock_sound (start := 1044) (count := 4) (by decide +kernel) i hl hh
private theorem checked1040_1048 (i : Nat) (hl : 1040 ≤ i) (hh : i < 1048) :
    checkRoot i = true :=
  replay_split checked1040_1044 checked1044_1048 i hl hh
private theorem checked1048_1052 (i : Nat) (hl : 1048 ≤ i) (hh : i < 1052) :
    checkRoot i = true :=
  checkBlock_sound (start := 1048) (count := 4) (by decide +kernel) i hl hh
private theorem checked1052_1056 (i : Nat) (hl : 1052 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  checkBlock_sound (start := 1052) (count := 4) (by decide +kernel) i hl hh
private theorem checked1048_1056 (i : Nat) (hl : 1048 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  replay_split checked1048_1052 checked1052_1056 i hl hh
private theorem checked1040_1056 (i : Nat) (hl : 1040 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  replay_split checked1040_1048 checked1048_1056 i hl hh
private theorem checked1024_1056 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  replay_split checked1024_1040 checked1040_1056 i hl hh
private theorem checked1056_1060 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1060) :
    checkRoot i = true :=
  checkBlock_sound (start := 1056) (count := 4) (by decide +kernel) i hl hh
private theorem checked1060_1064 (i : Nat) (hl : 1060 ≤ i) (hh : i < 1064) :
    checkRoot i = true :=
  checkBlock_sound (start := 1060) (count := 4) (by decide +kernel) i hl hh
private theorem checked1056_1064 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1064) :
    checkRoot i = true :=
  replay_split checked1056_1060 checked1060_1064 i hl hh
private theorem checked1064_1068 (i : Nat) (hl : 1064 ≤ i) (hh : i < 1068) :
    checkRoot i = true :=
  checkBlock_sound (start := 1064) (count := 4) (by decide +kernel) i hl hh
private theorem checked1068_1072 (i : Nat) (hl : 1068 ≤ i) (hh : i < 1072) :
    checkRoot i = true :=
  checkBlock_sound (start := 1068) (count := 4) (by decide +kernel) i hl hh
private theorem checked1064_1072 (i : Nat) (hl : 1064 ≤ i) (hh : i < 1072) :
    checkRoot i = true :=
  replay_split checked1064_1068 checked1068_1072 i hl hh
private theorem checked1056_1072 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1072) :
    checkRoot i = true :=
  replay_split checked1056_1064 checked1064_1072 i hl hh
private theorem checked1072_1076 (i : Nat) (hl : 1072 ≤ i) (hh : i < 1076) :
    checkRoot i = true :=
  checkBlock_sound (start := 1072) (count := 4) (by decide +kernel) i hl hh
private theorem checked1076_1080 (i : Nat) (hl : 1076 ≤ i) (hh : i < 1080) :
    checkRoot i = true :=
  checkBlock_sound (start := 1076) (count := 4) (by decide +kernel) i hl hh
private theorem checked1072_1080 (i : Nat) (hl : 1072 ≤ i) (hh : i < 1080) :
    checkRoot i = true :=
  replay_split checked1072_1076 checked1076_1080 i hl hh
private theorem checked1080_1084 (i : Nat) (hl : 1080 ≤ i) (hh : i < 1084) :
    checkRoot i = true :=
  checkBlock_sound (start := 1080) (count := 4) (by decide +kernel) i hl hh
private theorem checked1084_1088 (i : Nat) (hl : 1084 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  checkBlock_sound (start := 1084) (count := 4) (by decide +kernel) i hl hh
private theorem checked1080_1088 (i : Nat) (hl : 1080 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1080_1084 checked1084_1088 i hl hh
private theorem checked1072_1088 (i : Nat) (hl : 1072 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1072_1080 checked1080_1088 i hl hh
private theorem checked1056_1088 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1056_1072 checked1072_1088 i hl hh
private theorem checked1024_1088 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1024_1056 checked1056_1088 i hl hh
private theorem checked1088_1092 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1092) :
    checkRoot i = true :=
  checkBlock_sound (start := 1088) (count := 4) (by decide +kernel) i hl hh
private theorem checked1092_1096 (i : Nat) (hl : 1092 ≤ i) (hh : i < 1096) :
    checkRoot i = true :=
  checkBlock_sound (start := 1092) (count := 4) (by decide +kernel) i hl hh
private theorem checked1088_1096 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1096) :
    checkRoot i = true :=
  replay_split checked1088_1092 checked1092_1096 i hl hh
private theorem checked1096_1100 (i : Nat) (hl : 1096 ≤ i) (hh : i < 1100) :
    checkRoot i = true :=
  checkBlock_sound (start := 1096) (count := 4) (by decide +kernel) i hl hh
private theorem checked1100_1104 (i : Nat) (hl : 1100 ≤ i) (hh : i < 1104) :
    checkRoot i = true :=
  checkBlock_sound (start := 1100) (count := 4) (by decide +kernel) i hl hh
private theorem checked1096_1104 (i : Nat) (hl : 1096 ≤ i) (hh : i < 1104) :
    checkRoot i = true :=
  replay_split checked1096_1100 checked1100_1104 i hl hh
private theorem checked1088_1104 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1104) :
    checkRoot i = true :=
  replay_split checked1088_1096 checked1096_1104 i hl hh
private theorem checked1104_1108 (i : Nat) (hl : 1104 ≤ i) (hh : i < 1108) :
    checkRoot i = true :=
  checkBlock_sound (start := 1104) (count := 4) (by decide +kernel) i hl hh
private theorem checked1108_1112 (i : Nat) (hl : 1108 ≤ i) (hh : i < 1112) :
    checkRoot i = true :=
  checkBlock_sound (start := 1108) (count := 4) (by decide +kernel) i hl hh
private theorem checked1104_1112 (i : Nat) (hl : 1104 ≤ i) (hh : i < 1112) :
    checkRoot i = true :=
  replay_split checked1104_1108 checked1108_1112 i hl hh
private theorem checked1112_1116 (i : Nat) (hl : 1112 ≤ i) (hh : i < 1116) :
    checkRoot i = true :=
  checkBlock_sound (start := 1112) (count := 4) (by decide +kernel) i hl hh
private theorem checked1116_1120 (i : Nat) (hl : 1116 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  checkBlock_sound (start := 1116) (count := 4) (by decide +kernel) i hl hh
private theorem checked1112_1120 (i : Nat) (hl : 1112 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  replay_split checked1112_1116 checked1116_1120 i hl hh
private theorem checked1104_1120 (i : Nat) (hl : 1104 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  replay_split checked1104_1112 checked1112_1120 i hl hh
private theorem checked1088_1120 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  replay_split checked1088_1104 checked1104_1120 i hl hh
private theorem checked1120_1124 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1124) :
    checkRoot i = true :=
  checkBlock_sound (start := 1120) (count := 4) (by decide +kernel) i hl hh
private theorem checked1124_1128 (i : Nat) (hl : 1124 ≤ i) (hh : i < 1128) :
    checkRoot i = true :=
  checkBlock_sound (start := 1124) (count := 4) (by decide +kernel) i hl hh
private theorem checked1120_1128 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1128) :
    checkRoot i = true :=
  replay_split checked1120_1124 checked1124_1128 i hl hh
private theorem checked1128_1132 (i : Nat) (hl : 1128 ≤ i) (hh : i < 1132) :
    checkRoot i = true :=
  checkBlock_sound (start := 1128) (count := 4) (by decide +kernel) i hl hh
private theorem checked1132_1136 (i : Nat) (hl : 1132 ≤ i) (hh : i < 1136) :
    checkRoot i = true :=
  checkBlock_sound (start := 1132) (count := 4) (by decide +kernel) i hl hh
private theorem checked1128_1136 (i : Nat) (hl : 1128 ≤ i) (hh : i < 1136) :
    checkRoot i = true :=
  replay_split checked1128_1132 checked1132_1136 i hl hh
private theorem checked1120_1136 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1136) :
    checkRoot i = true :=
  replay_split checked1120_1128 checked1128_1136 i hl hh
private theorem checked1136_1140 (i : Nat) (hl : 1136 ≤ i) (hh : i < 1140) :
    checkRoot i = true :=
  checkBlock_sound (start := 1136) (count := 4) (by decide +kernel) i hl hh
private theorem checked1140_1144 (i : Nat) (hl : 1140 ≤ i) (hh : i < 1144) :
    checkRoot i = true :=
  checkBlock_sound (start := 1140) (count := 4) (by decide +kernel) i hl hh
private theorem checked1136_1144 (i : Nat) (hl : 1136 ≤ i) (hh : i < 1144) :
    checkRoot i = true :=
  replay_split checked1136_1140 checked1140_1144 i hl hh
private theorem checked1144_1148 (i : Nat) (hl : 1144 ≤ i) (hh : i < 1148) :
    checkRoot i = true :=
  checkBlock_sound (start := 1144) (count := 4) (by decide +kernel) i hl hh
private theorem checked1148_1152 (i : Nat) (hl : 1148 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  checkBlock_sound (start := 1148) (count := 4) (by decide +kernel) i hl hh
private theorem checked1144_1152 (i : Nat) (hl : 1144 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1144_1148 checked1148_1152 i hl hh
private theorem checked1136_1152 (i : Nat) (hl : 1136 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1136_1144 checked1144_1152 i hl hh
private theorem checked1120_1152 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1120_1136 checked1136_1152 i hl hh
private theorem checked1088_1152 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1088_1120 checked1120_1152 i hl hh
private theorem checked1024_1152 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1024_1088 checked1088_1152 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1024 ≤ i)
    (hh : i < 1152) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1024_1152 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1024
