import {createElement, BookOpen, X, Maximize, Minimize, ArrowUpRight, PanelRight, Plus, Minus, Scan, Play, Pause, RotateCcw, StepForward, ChevronRight, ChevronLeft, Shuffle, Waypoints, Grid3x3, Box, Orbit, Crosshair, ArrowLeft, Search, Settings2, Layers, LayoutGrid, Aperture, Waves, SlidersHorizontal, Dices, ArrowLeftRight, Microscope, ZoomIn, Move, Rotate3d, Hand, Repeat2, MousePointer2, ArrowRight, Ellipsis, CornerDownRight, CircleHelp, ExternalLink, Focus, Check, ChevronDown, Sparkles } from 'lucide'
const paths = {book:BookOpen, close:X, expand:Maximize, shrink:Minimize, external:ArrowUpRight, panel:PanelRight, plus:Plus, minus:Minus, fit:Scan, play:Play, pause:Pause, repeat:RotateCcw, next:StepForward, right:ChevronRight, left:ChevronLeft, shuffle:Shuffle, graph:Waypoints, grid:Grid3x3, box:Box, orbit:Orbit, target:Crosshair, back:ArrowLeft, search:Search, settings:Settings2, layers:Layers, cells:LayoutGrid, aperture:Aperture, wave:Waves, sliders:SlidersHorizontal, dice:Dices, exchange:ArrowLeftRight, microscope:Microscope, zoom:ZoomIn, move:Move, rotate:Rotate3d, hand:Hand, loop:Repeat2, pointer:MousePointer2, arrow:ArrowRight, more:Ellipsis, corner:CornerDownRight, help:CircleHelp, link:ExternalLink, focus:Focus, check:Check, down:ChevronDown, spark:Sparkles}
export type Icon=keyof typeof paths
export function icon(name:Icon,size=16){
  const el=createElement(paths[name])
  el.setAttribute('width',String(size));el.setAttribute('height',String(size))
  el.setAttribute('stroke-width','1.7');el.setAttribute('aria-hidden','true')
  return el.outerHTML
}
